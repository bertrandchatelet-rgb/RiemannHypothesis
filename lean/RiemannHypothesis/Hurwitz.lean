/-
# Hurwitz.lean — théorème de Hurwitz (zéros préservés à la limite), prouvé

Élimine l'axiome `hurwitz_real_zeros` (E3Convergence.lean) : si `fₙ → f` uniformément sur les
compacts, chaque `fₙ` holomorphe à zéros réels, `f` holomorphe non identiquement nulle, alors les
zéros de `f` sont réels.

Chaîne (contraposition) :
  1. empaquetage : factorisation `f = (z−c)^m·g` (forme normale locale) ⟹ petit cercle où
     `∮ f'/f = 2πi·m ≠ 0`  (principe de l'argument, `Rouche.lean`).
  2. convergence : `fₙ → f` uniformément ⟹ `∮ fₙ'/fₙ → ∮ f'/f`.
  3. assemblage : `∮ f'/f ≠ 0` ⟹ pour `n` grand `∮ fₙ'/fₙ ≠ 0` ⟹ (contraposée du principe de
     l'argument) `fₙ` a un zéro dans le petit disque ; choisi hors de l'axe réel ⟹ contradiction.
-/

import RiemannHypothesis.Rouche

open Complex Filter Set
open scoped Topology

namespace Hurwitz

/-- **Étape 1 (empaquetage)** : si `f` est entière, `f ≠ 0`, `f c = 0`, alors pour tout `ε > 0` il
existe un entier `m ≥ 1` et un rayon `0 < R < ε` tels que `f` ne s'annule pas sur `sphere c R` et
`∮_{C(c,R)} f'/f = 2πi·m`. (La factorisation locale `f = (z−c)^m·g`, `g c ≠ 0`, fournit le rayon
arbitrairement petit par le principe de l'argument.) -/
theorem exists_circle_logDeriv_eq_two_pi_I_mul
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h_ne : f ≠ 0) {c : ℂ} (hc : f c = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ R : ℝ, 0 < R ∧ R < ε ∧
      (∀ z ∈ Metric.sphere c R, f z ≠ 0) ∧
      circleIntegral (fun z => logDeriv f z) c R = 2 * Real.pi * Complex.I * m := by
  have hf_an : AnalyticOnNhd ℂ f Set.univ := (analyticOnNhd_univ_iff_differentiable).2 hf
  have hf_at : AnalyticAt ℂ f c := hf_an c (Set.mem_univ c)
  have h_not_ev : ¬ ∀ᶠ z in 𝓝 c, f z = 0 := by
    intro h_ev
    have h_eq : Set.EqOn f 0 Set.univ :=
      hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ c) h_ev
    exact h_ne (funext fun z => h_eq (Set.mem_univ z))
  rcases (hf_at.exists_eventuallyEq_pow_smul_nonzero_iff).2 h_not_ev with
    ⟨m, g, hg_at, hg_ne_c, h_fac⟩
  have h_fac_mul : ∀ᶠ z in 𝓝 c, f z = (z - c) ^ m * g z :=
    h_fac.mono (fun z hz => by simpa [smul_eq_mul] using hz)
  have hm_pos : 0 < m := by
    by_contra hm
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    have h_fac_c : f c = (c - c) ^ m • g c := EventuallyEq.eq_of_nhds h_fac
    rw [hm0, pow_zero, one_smul] at h_fac_c
    exact hg_ne_c ((hc.symm.trans h_fac_c).symm)
  -- Rayons des propriétés « éventuelles ».
  rcases Metric.mem_nhds_iff.mp h_fac_mul with ⟨r₁, hr₁pos, hr₁sub⟩
  have hg_ne_nhds : ∀ᶠ z in 𝓝 c, g z ≠ 0 := ContinuousAt.eventually_ne hg_at.continuousAt hg_ne_c
  rcases Metric.mem_nhds_iff.mp hg_ne_nhds with ⟨r₂, hr₂pos, hr₂sub⟩
  rcases hg_at with ⟨p, r₃, hp⟩
  have hg_an_eball : AnalyticOnNhd ℂ g (Metric.eball c r₃) := hp.analyticOnNhd
  rcases Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds c hp.r_pos) with ⟨r₃', hr₃'pos, hr₃'sub⟩
  have hg_an_ball : AnalyticOnNhd ℂ g (Metric.ball c r₃') := hg_an_eball.mono hr₃'sub
  -- Choix de `R` petit devant tous ces rayons et devant `ε`.
  let R₀ : ℝ := min r₁ (min r₂ (min r₃' ε))
  let R : ℝ := R₀ / 3
  have hR₀_le_r₁ : R₀ ≤ r₁ := min_le_left _ _
  have hR₀_le_r₂ : R₀ ≤ r₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hR₀_le_r₃' : R₀ ≤ r₃' := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hR₀_le_ε : R₀ ≤ ε := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hR_pos : 0 < R := by positivity
  have hR_lt_ε : R < ε := by
    dsimp [R]
    nlinarith [hε]
  have h_2R_lt_r₁ : 2 * R < r₁ := by
    dsimp [R]
    nlinarith [hr₁pos]
  have h_R_lt_r₂ : R < r₂ := by
    dsimp [R]
    nlinarith [hr₂pos]
  have h_R_lt_r₃' : R < r₃' := by
    dsimp [R]
    nlinarith [hr₃'pos]
  refine ⟨m, hm_pos, R, hR_pos, hR_lt_ε, ?_, ?_⟩
  · -- f ≠ 0 sur la sphère.
    intro z hz
    have hz_ne : z ≠ c := by
      intro h; subst z
      rw [Metric.mem_sphere, dist_self] at hz
      nlinarith [hR_pos]
    have hz_ball_r₁ : z ∈ Metric.ball c r₁ := by
      rw [Metric.mem_ball]
      rw [Metric.mem_sphere] at hz
      nlinarith [h_2R_lt_r₁]
    have hfz : f z = (z - c) ^ m * g z := hr₁sub hz_ball_r₁
    have hz_ball_r₂ : z ∈ Metric.ball c r₂ := by
      rw [Metric.mem_ball]
      rw [Metric.mem_sphere] at hz
      nlinarith [h_R_lt_r₂]
    have hgz_ne : g z ≠ 0 := hr₂sub hz_ball_r₂
    intro hfz_zero
    have hzero : (z - c) ^ m * g z = 0 := by
      rw [← hfz, hfz_zero]
    rcases mul_eq_zero.mp hzero with hpow | hgzero
    · exact (pow_ne_zero m (sub_ne_zero.mpr hz_ne)) hpow
    · exact hgz_ne hgzero
  · -- ∮ f'/f = 2πi·m via le principe de l'argument.
    have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall c R) := by
      apply hg_an_ball.mono
      intro z hz
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hz
      nlinarith [h_R_lt_r₃']
    have hg_ne : ∀ z ∈ Metric.closedBall c R, g z ≠ 0 := by
      intro z hz
      have hz_ball : z ∈ Metric.ball c r₂ := by
        rw [Metric.mem_ball]
        rw [Metric.mem_closedBall] at hz
        nlinarith [h_R_lt_r₂]
      exact hr₂sub hz_ball
    have h_fac_R : ∀ z ∈ Metric.ball c (2 * R), f z = (z - c) ^ m * g z := by
      intro z hz
      have hz_ball : z ∈ Metric.ball c r₁ := by
        rw [Metric.mem_ball]
        rw [Metric.mem_ball] at hz
        nlinarith [h_2R_lt_r₁]
      exact hr₁sub hz_ball
    exact circleIntegral_logDeriv_eq_two_pi_I_mul hR_pos m hg_an hg_ne h_fac_R

/-- `logDeriv f` est continue sur `s` dès que `f` est holomorphe et sans zéro sur `s`. -/
private lemma logDeriv_continuousOn_of_differentiable_ne
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) {s : Set ℂ}
    (h_ne : ∀ z ∈ s, f z ≠ 0) : ContinuousOn (logDeriv f) s := by
  have hf_an : AnalyticOnNhd ℂ f Set.univ := (analyticOnNhd_univ_iff_differentiable).2 hf
  change ContinuousOn (fun z => deriv f z / f z) s
  exact ContinuousOn.div
    ((AnalyticOnNhd.deriv hf_an).continuousOn.mono (subset_univ s))
    (hf_an.continuousOn.mono (subset_univ s))
    h_ne

/-- Si `fₙ → f` uniformément sur un compact `s` et `f ≠ 0` sur `s`, alors `fₙ ≠ 0` sur `s`
éventuellement. (Le minimum de `‖f‖` sur le compact est strictement positif.) -/
theorem eventually_ne_of_tendstoUniformlyOn
    {α : Type*} {l : Filter α} {f : α → ℂ → ℂ} {g : ℂ → ℂ} {s : Set ℂ}
    (hg_cont : ContinuousOn g s) (hs : IsCompact s)
    (hg_ne : ∀ z ∈ s, g z ≠ 0)
    (hconv : TendstoUniformlyOn f g l s) :
    ∀ᶠ n in l, ∀ z ∈ s, f n z ≠ 0 := by
  have hmin : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ z ∈ s, m₀ ≤ ‖g z‖ := by
    apply IsCompact.exists_forall_le' hs
    · exact hg_cont.norm
    · intro b hb
      exact norm_pos_iff.mpr (hg_ne b hb)
  rcases hmin with ⟨m₀, hm₀pos, hm₀le⟩
  have hclose : ∀ᶠ n in l, ∀ z ∈ s, dist (g z) (f n z) < m₀ / 2 :=
    (Metric.tendstoUniformlyOn_iff.mp hconv) (m₀ / 2) (by positivity)
  filter_upwards [hclose] with n hn
  intro z hz hfz
  have hclose_z := hn z hz
  have hg_norm_lt : ‖g z‖ < m₀ := by
    rw [hfz] at hclose_z
    have hd : dist (g z) (0 : ℂ) = ‖g z‖ := by simp
    rw [hd] at hclose_z
    nlinarith [hclose_z, hm₀pos]
  nlinarith [hm₀le z hz, hg_norm_lt]

/-- **Étape 2 (convergence)** : `fₙ → f` uniformément sur `closedBall c (2R)`, `f` holomorphe,
`f ≠ 0` sur `sphere c R` ⟹ `∮ fₙ'/fₙ → ∮ f'/f`. -/
theorem tendsto_circleIntegral_logDeriv_of_tendstoUniformlyOn
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {f : α → ℂ → ℂ} {g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R)
    (hg : Differentiable ℂ g) (hf : ∀ n, Differentiable ℂ (f n))
    (hg_ne : ∀ z ∈ Metric.sphere c R, g z ≠ 0)
    (hconv : TendstoUniformlyOn f g l (Metric.closedBall c (2 * R))) :
    Tendsto (fun n => circleIntegral (fun z => logDeriv (f n) z) c R) l
      (𝓝 (circleIntegral (fun z => logDeriv g z) c R)) := by
  have hg_an : AnalyticOnNhd ℂ g Set.univ := (analyticOnNhd_univ_iff_differentiable).2 hg
  -- (a) uniforme ⟹ localement uniforme sur l'ouvert `ball c (2R)`.
  have hloc : TendstoLocallyUniformlyOn f g l (Metric.ball c (2 * R)) :=
    (hconv.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
  -- (b) dérivées localement uniformes.
  have hderiv_loc : TendstoLocallyUniformlyOn (deriv ∘ f) (deriv g) l (Metric.ball c (2 * R)) :=
    hloc.deriv (Eventually.of_forall (fun n => fun x hx => (hf n x).differentiableWithinAt))
      Metric.isOpen_ball
  -- (c) quotient `logDeriv = deriv / f` : localement uniforme sur l'ouvert `U` où `g ≠ 0`.
  let U : Set ℂ := Metric.ball c (2 * R) ∩ {z | g z ≠ 0}
  have hderiv_U : TendstoLocallyUniformlyOn (deriv ∘ f) (deriv g) l U :=
    hderiv_loc.mono (fun z hz => hz.1)
  have hf_U : TendstoLocallyUniformlyOn f g l U :=
    hloc.mono (fun z hz => hz.1)
  have hdiv : TendstoLocallyUniformlyOn (deriv ∘ f / f) (deriv g / g) l U :=
    TendstoLocallyUniformlyOn.div₀ hderiv_U hf_U
      ((AnalyticOnNhd.deriv hg_an).continuousOn.mono (subset_univ U))
      (hg_an.continuousOn.mono (subset_univ U))
      (fun z hz => hz.2)
  -- (d) restreindre à la sphère (⊆ U), compacte ⟹ uniforme.
  have hlog_sph_loc : TendstoLocallyUniformlyOn (fun n => logDeriv (f n)) (logDeriv g) l
      (Metric.sphere c R) := by
    have hmono : TendstoLocallyUniformlyOn (deriv ∘ f / f) (deriv g / g) l (Metric.sphere c R) :=
      hdiv.mono (fun z hz => ⟨by
        rw [Metric.mem_ball]
        rw [Metric.mem_sphere] at hz
        nlinarith [hR], hg_ne z hz⟩)
    change TendstoLocallyUniformlyOn (deriv ∘ f / f) (deriv g / g) l (Metric.sphere c R)
    exact hmono
  have hlog_unif : TendstoUniformlyOn (fun n => logDeriv (f n)) (logDeriv g) l (Metric.sphere c R) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere c R)).1 hlog_sph_loc
  -- (e) continuité éventuelle de `logDeriv (f n)` sur la sphère.
  have hcont : ∀ᶠ n in l, ContinuousOn (logDeriv (f n)) (Metric.sphere c R) := by
    have h_ne_ev := eventually_ne_of_tendstoUniformlyOn
      (hg.continuous.continuousOn.mono (subset_univ _)) (isCompact_sphere c R) hg_ne
      (hconv.mono (fun z hz => by
        rw [Metric.mem_closedBall]
        rw [Metric.mem_sphere] at hz
        nlinarith [hR]))
    filter_upwards [h_ne_ev] with n hn
    exact logDeriv_continuousOn_of_differentiable_ne (f n) (hf n) hn
  -- (f) convergence des intégrales sur le cercle.
  exact TendstoUniformlyOn.tendsto_circleIntegral_of_continuousOn hR.le hcont hlog_unif

/-- **Étape 3 (assemblage) — théorème de Hurwitz (1889)** : si `fₙ → f` uniformément sur les
compacts, chaque `fₙ` holomorphe à zéros réels, `f` holomorphe non identiquement nulle, alors les
zéros de `f` sont réels. Preuve par contraposition : un zéro `z` de `f` hors de l'axe réel force,
via le principe de l'argument et la convergence des intégrales de dérivée logarithmique, un zéro de
`fₙ` hors de l'axe réel pour `n` grand. -/
theorem hurwitz_real_zeros_of_uniform
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated] [NeBot l]
    (f : ℂ → ℂ) (f_seq : α → ℂ → ℂ)
    (hf_holo : Differentiable ℂ f)
    (hf_seq_holo : ∀ n, Differentiable ℂ (f_seq n))
    (h_converge : ∀ K : Set ℂ, IsCompact K → TendstoUniformlyOn f_seq f l K)
    (h_zeros_real : ∀ n, ∀ z : ℂ, f_seq n z = 0 → z.im = 0)
    (h_f_nonzero : f ≠ 0) :
    ∀ z : ℂ, f z = 0 → z.im = 0 := by
  intro z hz
  by_contra h_im
  have h_im_ne : z.im ≠ 0 := h_im
  have h_abs_im_pos : 0 < |z.im| := abs_pos.mpr h_im_ne
  rcases exists_circle_logDeriv_eq_two_pi_I_mul f hf_holo h_f_nonzero hz h_abs_im_pos with
    ⟨m, hm_pos, R, hR_pos, hR_lt_im, h_sphere_ne, h_int⟩
  have hconv_2R : TendstoUniformlyOn f_seq f l (Metric.closedBall z (2 * R)) :=
    h_converge (Metric.closedBall z (2 * R)) (isCompact_closedBall z (2 * R))
  have h_tendsto_int := tendsto_circleIntegral_logDeriv_of_tendstoUniformlyOn
    hR_pos hf_holo hf_seq_holo h_sphere_ne hconv_2R
  -- ∮ f'/f = 2πi·m ≠ 0.
  have h_int_ne : circleIntegral (fun w => logDeriv f w) z R ≠ 0 := by
    rw [h_int]
    refine mul_ne_zero ?_ ?_
    · have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero
    · exact Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
  -- éventuellement : ∮ fₙ'/fₙ ≠ 0.
  have h_ev_int : ∀ᶠ n in l,
      circleIntegral (fun w => logDeriv (f_seq n) w) z R ≠ 0 :=
    h_tendsto_int.eventually_ne h_int_ne
  -- éventuellement : fₙ ≠ 0 sur la sphère.
  have h_ev_sphere : ∀ᶠ n in l, ∀ w ∈ Metric.sphere z R, f_seq n w ≠ 0 :=
    eventually_ne_of_tendstoUniformlyOn
      (hf_holo.continuous.continuousOn.mono (subset_univ _)) (isCompact_sphere z R) h_sphere_ne
      (hconv_2R.mono (fun w hw => by
        rw [Metric.mem_closedBall]
        rw [Metric.mem_sphere] at hw
        nlinarith [hR_pos]))
  rcases (h_ev_int.and h_ev_sphere).exists with ⟨N, hN_int, hN_sphere⟩
  -- f_seq N a un zéro dans `ball z R`.
  have h_zero : ∃ w ∈ Metric.ball z R, f_seq N w = 0 := by
    apply exists_zero_of_circleIntegral_logDeriv_ne_zero hR_pos
    · exact ((analyticOnNhd_univ_iff_differentiable).2 (hf_seq_holo N)).mono (subset_univ _)
    · exact hN_sphere
    · exact hN_int
  rcases h_zero with ⟨w, hw_ball, hw_zero⟩
  -- w est hors de l'axe réel.
  have hw_im_ne : w.im ≠ 0 := by
    intro hw_im
    have h_dist : dist w z < R := Metric.mem_ball.mp hw_ball
    have h_le : |z.im - w.im| ≤ dist w z := by
      have h_abs := abs_im_le_norm (z - w)
      rw [Complex.sub_im] at h_abs
      simpa [Complex.dist_eq, dist_comm] using h_abs
    have h_lt : |z.im| < |z.im| := by
      calc
        |z.im| = |z.im - w.im| := by rw [hw_im, sub_zero]
        _ ≤ dist w z := h_le
        _ < R := h_dist
        _ < |z.im| := hR_lt_im
    exact (lt_irrefl _) h_lt
  have h_im_zero : w.im = 0 := h_zeros_real N w hw_zero
  exact hw_im_ne h_im_zero

/-- **Théorème de Hurwitz (1889) — version bande** : si `fₙ → f` uniformément sur les compacts
**de la bande** `{|ℑz| < 1/2}`, chaque `fₙ` holomorphe à zéros réels, `f` holomorphe non
identiquement nulle, alors les zéros de `f` **dans la bande** sont réels.

Preuve : identique à `hurwitz_real_zeros_of_uniform`, mais on choisit le rayon `R` assez petit
(`R < min(|ℑz|, (1/2 − |ℑz|)/2)`) pour que la boule `closedBall z (2R)` reste **dans la bande**
(c'est là que la convergence est connue) **et** hors de l'axe réel (`R < |ℑz|`). -/
theorem hurwitz_real_zeros_of_uniform_on_strip
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated] [NeBot l]
    (f : ℂ → ℂ) (f_seq : α → ℂ → ℂ)
    (hf_holo : Differentiable ℂ f)
    (hf_seq_holo : ∀ n, Differentiable ℂ (f_seq n))
    (h_converge : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, |z.im| < 1 / 2) → TendstoUniformlyOn f_seq f l K)
    (h_zeros_real : ∀ n, ∀ z : ℂ, f_seq n z = 0 → z.im = 0)
    (h_f_nonzero : f ≠ 0) :
    ∀ z : ℂ, |z.im| < 1 / 2 → f z = 0 → z.im = 0 := by
  intro z hz_strip hz
  by_contra h_im
  have h_im_ne : z.im ≠ 0 := h_im
  have h_abs_im_pos : 0 < |z.im| := abs_pos.mpr h_im_ne
  let ε : ℝ := min |z.im| ((1 / 2 - |z.im|) / 2)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact lt_min h_abs_im_pos (div_pos (by linarith [hz_strip]) (by norm_num))
  rcases exists_circle_logDeriv_eq_two_pi_I_mul f hf_holo h_f_nonzero hz hε_pos with
    ⟨m, hm_pos, R, hR_pos, hR_lt_ε, h_sphere_ne, h_int⟩
  have hR_lt_im : R < |z.im| := by
    have hε_le : ε ≤ |z.im| := by dsimp [ε]; exact min_le_left _ _
    exact lt_of_lt_of_le hR_lt_ε hε_le
  have hR_strip : 2 * R < 1 / 2 - |z.im| := by
    have hε_le : ε ≤ (1 / 2 - |z.im|) / 2 := by dsimp [ε]; exact min_le_right _ _
    have hR_lt : R < (1 / 2 - |z.im|) / 2 := lt_of_lt_of_le hR_lt_ε hε_le
    linarith
  have hball_strip : ∀ w ∈ Metric.closedBall z (2 * R), |w.im| < 1 / 2 := by
    intro w hw
    have hdist : dist w z ≤ 2 * R := by simpa [Metric.mem_closedBall] using hw
    have hle : |w.im - z.im| ≤ dist w z := by
      have h_abs := abs_im_le_norm (w - z)
      rw [Complex.sub_im] at h_abs
      simpa [Complex.dist_eq] using h_abs
    have hmain : |w.im| ≤ |z.im| + 2 * R := by
      have htri := norm_add_le (w.im - z.im) (z.im)
      have hsum : (w.im - z.im) + z.im = w.im := by ring
      rw [hsum] at htri
      have htri' : |w.im| ≤ |w.im - z.im| + |z.im| := by
        simpa [Real.norm_eq_abs] using htri
      have hle2 : |w.im - z.im| ≤ 2 * R := le_trans hle hdist
      linarith
    linarith
  have hconv_2R : TendstoUniformlyOn f_seq f l (Metric.closedBall z (2 * R)) :=
    h_converge (Metric.closedBall z (2 * R)) (isCompact_closedBall z (2 * R)) hball_strip
  have h_tendsto_int := tendsto_circleIntegral_logDeriv_of_tendstoUniformlyOn
    hR_pos hf_holo hf_seq_holo h_sphere_ne hconv_2R
  have h_int_ne : circleIntegral (fun w => logDeriv f w) z R ≠ 0 := by
    rw [h_int]
    refine mul_ne_zero ?_ ?_
    · have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero
    · exact Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
  have h_ev_int : ∀ᶠ n in l, circleIntegral (fun w => logDeriv (f_seq n) w) z R ≠ 0 :=
    h_tendsto_int.eventually_ne h_int_ne
  have h_ev_sphere : ∀ᶠ n in l, ∀ w ∈ Metric.sphere z R, f_seq n w ≠ 0 :=
    eventually_ne_of_tendstoUniformlyOn
      (hf_holo.continuous.continuousOn.mono (subset_univ _)) (isCompact_sphere z R) h_sphere_ne
      (hconv_2R.mono (fun w hw => by
        rw [Metric.mem_closedBall]
        rw [Metric.mem_sphere] at hw
        nlinarith [hR_pos]))
  rcases (h_ev_int.and h_ev_sphere).exists with ⟨N, hN_int, hN_sphere⟩
  have h_zero : ∃ w ∈ Metric.ball z R, f_seq N w = 0 := by
    apply exists_zero_of_circleIntegral_logDeriv_ne_zero hR_pos
    · exact ((analyticOnNhd_univ_iff_differentiable).2 (hf_seq_holo N)).mono (subset_univ _)
    · exact hN_sphere
    · exact hN_int
  rcases h_zero with ⟨w, hw_ball, hw_zero⟩
  have hw_im_ne : w.im ≠ 0 := by
    intro hw_im
    have h_dist : dist w z < R := Metric.mem_ball.mp hw_ball
    have h_le : |z.im - w.im| ≤ dist w z := by
      have h_abs := abs_im_le_norm (z - w)
      rw [Complex.sub_im] at h_abs
      simpa [Complex.dist_eq, dist_comm] using h_abs
    have h_lt : |z.im| < |z.im| := by
      calc
        |z.im| = |z.im - w.im| := by rw [hw_im, sub_zero]
        _ ≤ dist w z := h_le
        _ < R := h_dist
        _ < |z.im| := hR_lt_im
    exact (lt_irrefl _) h_lt
  have h_im_zero : w.im = 0 := h_zeros_real N w hw_zero
  exact hw_im_ne h_im_zero

end Hurwitz

