/-
# Rouche.lean — théorème de Rouché (prérequis de Hurwitz, ⛔ dans mathlib)

Objectif : formaliser Rouché (puis Hurwitz, pour éliminer l'axiome `hurwitz_real_zeros`).

Chaîne classique :
  principe de l'argument  ⟸  formule de Cauchy (mathlib ✅)  ⟸  indice (winding number)
  Rouché  ⟸  principe de l'argument
  Hurwitz ⟸  Rouché

Premier maillon (ce fichier) : l'INDICE du cercle autour de son centre vaut 1 — cas `f ≡ 1` de la
formule intégrale de Cauchy (`Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable`).
-/

import Mathlib

open Complex
open scoped Topology

/-- **L'indice (winding number) du cercle `C(c,R)` autour de son centre vaut `1`** :
`∮_{C(c,R)} (z−c)⁻¹ dz = 2πi`. C'est le cas `f ≡ 1` de la formule intégrale de Cauchy, le maillon
fondateur du principe de l'argument. -/
theorem circleIntegral_inv_sub_eq_two_pi_I (c : ℂ) {R : ℝ} (hR : 0 < R) :
    circleIntegral (fun z : ℂ ↦ (z - c)⁻¹) c R = 2 * Real.pi * Complex.I := by
  have h := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (E := ℂ) (s := ∅) (R := R) (c := c) (w := c) (f := fun _ : ℂ => (1 : ℂ))
    (by simp) (by simpa [Metric.mem_ball, dist_self] using hR)
    (continuousOn_const) (by intro x hx; exact differentiableAt_const _)
  simpa using h

-- Prochaine étape : le PRINCIPE DE L'ARGUMENT (nombre de zéros = (2πi)⁻¹ ∮ f'/f dz),
-- à dériver de l'indice + la décomposition f = ∏ (z−z_j)^{m_j} · g (g sans zéro).
-- Puis Rouché, puis Hurwitz (pour éliminer l'axiome `hurwitz_real_zeros`).

/-- **Théorème de Cauchy (disque)** : une fonction holomorphe sur le disque `ball c R` a une
intégrale nulle sur le cercle `C(c,R)`. C'est la seconde moitié du principe de l'argument (avec
l'indice `circleIntegral_inv_sub_eq_two_pi_I`). -/
theorem circleIntegral_eq_zero_of_holomorphic {c : ℂ} {R : ℝ} (h0 : 0 ≤ R)
    {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (Metric.ball c R)) :
    circleIntegral f c R = 0 := by
  simpa using DiffContOnCl.circleIntegral_eq_zero h0 hf

-- Prochain maillon (⛔ à formaliser) : le PRINCIPE DE L'ARGUMENT —
--   (2πi)⁻¹ ∮_{C(c,R)} f'/f dz = Σ_j m_j  (nombre de zéros avec multiplicité).
-- Décomposition : f = ∏ (z−z_j)^{m_j} · g (g sans zéro, forme normale locale), puis
--   f'/f = Σ m_j (z−z_j)⁻¹ + g'/g, et ∮ g'/g = 0 (Cauchy, car g ≠ 0 ⟹ logDeriv g holomorphe),
--   ∮ (z−z_j)⁻¹ = 2πi (indice). Reste le plus dur : la FORME NORMALE LOCALE (factorisation).

/-- **Zéro isolé** : une fonction entière (`Differentiable ℂ f`) non identiquement nulle a ses
zéros isolés. Si `f ≠ 0`, alors `f` ne s'annule pas sur un voisinage épointé de tout point `z₀`.
C'est le **principe des zéros isolés** (`AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`),
combiné au **théorème d'identité** (`eqOn_zero_of_preconnected_of_eventuallyEq_zero`) sur `ℂ`
connexe : un zéro « partout sur un ouvert » se propagerait à `ℂ` entier. -/
theorem eventually_ne_zero_of_differentiable_ne_zero
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h_ne : f ≠ 0) (z₀ : ℂ) :
    ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, f z ≠ 0 := by
  have h_an : AnalyticOnNhd ℂ f Set.univ :=
    (analyticOnNhd_univ_iff_differentiable).2 hf
  have h_an_at : AnalyticAt ℂ f z₀ := h_an z₀ (Set.mem_univ z₀)
  have h_not_ev : ¬ ∀ᶠ z in 𝓝 z₀, f z = 0 := by
    intro h_ev
    have h_eq : Set.EqOn f 0 Set.univ :=
      h_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z₀) h_ev
    exact h_ne (funext fun z => h_eq (Set.mem_univ z))
  exact (h_an_at.eventually_eq_zero_or_eventually_ne_zero).resolve_left h_not_ev

/-- **Cercle sans zéro** : une fonction entière non nulle admet, autour de chaque zéro `z₀`, un
cercle de rayon > 0 sur lequel elle ne s'annule pas. C'est la reformulation géométrique du principe
des zéros isolés, qui fournit le cercle de Rouché. -/
theorem exists_circle_ne_zero_of_ne_zero
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h_ne : f ≠ 0) {z₀ : ℂ} (_hz : f z₀ = 0) :
    ∃ R > 0, ∀ z ∈ Metric.sphere z₀ R, f z ≠ 0 := by
  have h_ev : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, f z ≠ 0 :=
    eventually_ne_zero_of_differentiable_ne_zero f hf h_ne z₀
  rw [eventually_nhdsWithin_iff] at h_ev
  rcases Metric.mem_nhds_iff.mp h_ev with ⟨R, hRpos, hRsub⟩
  refine ⟨R / 2, by positivity, ?_⟩
  intro z hz_sphere
  have hz_ball : z ∈ Metric.ball z₀ R := by
    rw [Metric.mem_ball]
    rw [Metric.mem_sphere] at hz_sphere
    linarith
  have hz_ne : z ≠ z₀ := by
    intro hzz
    rw [hzz, Metric.mem_sphere, dist_self] at hz_sphere
    have hR2 : (0 : ℝ) = R / 2 := hz_sphere
    have hR2pos : (0 : ℝ) < R / 2 := by positivity
    linarith
  exact hRsub hz_ball (by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hz_ne)

/-- **Principe de l'argument, cas sans zéro** : si `f` est analytique au voisinage du disque fermé
et sans zéro sur celui-ci, alors la dérivée logarithmique `f'/f` est holomorphe sur le disque, donc
d'intégrale nulle sur le cercle : `∮_{C(c,R)} f'/f = 0`. C'est la moitié holomorphe du principe de
l'argument (l'autre moitié étant l'indice `circleIntegral_inv_sub_eq_two_pi_I`). -/
theorem circleIntegral_logDeriv_eq_zero_of_ne_zero
    {c : ℂ} {R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    (h_ne : ∀ z ∈ Metric.closedBall c R, f z ≠ 0) :
    circleIntegral (fun z => logDeriv f z) c R = 0 := by
  refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR (s := ∅) (by simp)
    ?cont ?diff
  · -- Continuité de `logDeriv f = deriv f / f` sur le disque fermé.
    have h_deriv_cont : ContinuousOn (deriv f) (Metric.closedBall c R) :=
      (AnalyticOnNhd.deriv hf).continuousOn
    have hf_cont : ContinuousOn f (Metric.closedBall c R) := hf.continuousOn
    have h_div : ContinuousOn (fun z => deriv f z / f z) (Metric.closedBall c R) :=
      ContinuousOn.div h_deriv_cont hf_cont h_ne
    change ContinuousOn (fun z => deriv f z / f z) (Metric.closedBall c R)
    exact h_div
  · -- Différentiabilité de `logDeriv f` sur le disque ouvert.
    intro z hz
    have hz_ball : z ∈ Metric.ball c R := by simpa using hz
    have hz_cb : z ∈ Metric.closedBall c R := Metric.ball_subset_closedBall hz_ball
    have hfz : AnalyticAt ℂ f z := hf z hz_cb
    have h_deriv : AnalyticAt ℂ (deriv f) z := hfz.deriv
    have h_inv : AnalyticAt ℂ f⁻¹ z := hfz.inv (h_ne z hz_cb)
    have h_prod : AnalyticAt ℂ ((deriv f) * f⁻¹) z := h_deriv.mul h_inv
    have h_log : AnalyticAt ℂ (fun w => logDeriv f w) z := by
      change AnalyticAt ℂ (fun w => deriv f w * (f w)⁻¹) z
      exact h_prod
    exact h_log.differentiableAt

/-- `logDeriv (z ↦ z - c) x = (x - c)⁻¹` : dérivée logarithmique de la translation. -/
lemma logDeriv_sub_const (c x : ℂ) : logDeriv (fun w => w - c) x = (x - c)⁻¹ := by
  simp [logDeriv_apply]

/-- **Principe de l'argument (zéro d'ordre `m` au centre)** : si `f = (z−c)^m · g` sur
`ball c (2R)`, `g` analytique et sans zéro sur `closedBall c R`, alors
`∮_{C(c,R)} f'/f = 2πi · m`. -/
theorem circleIntegral_logDeriv_eq_two_pi_I_mul
    {c : ℂ} {R : ℝ} (hR : 0 < R) {f g : ℂ → ℂ} (m : ℕ)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall c R))
    (hg_ne : ∀ z ∈ Metric.closedBall c R, g z ≠ 0)
    (h_fac : ∀ z ∈ Metric.ball c (2 * R), f z = (z - c) ^ m * g z) :
    circleIntegral (fun z => logDeriv f z) c R = 2 * Real.pi * Complex.I * m := by
  -- 1. Sur la sphère, `logDeriv f z = (m : ℂ) * (z - c)⁻¹ + logDeriv g z`.
  have h_log_pt : ∀ z ∈ Metric.sphere c R,
      logDeriv f z = (m : ℂ) * (z - c)⁻¹ + logDeriv g z := by
    intro z hz
    have hz_ne : z ≠ c := by
      intro h; subst z
      rw [Metric.mem_sphere, dist_self] at hz
      linarith
    have hz_ball : z ∈ Metric.ball c (2 * R) := by
      rw [Metric.mem_ball]
      rw [Metric.mem_sphere] at hz
      nlinarith [hR]
    have hz_cb : z ∈ Metric.closedBall c R := by
      rw [Metric.mem_closedBall]
      rw [Metric.mem_sphere] at hz
      exact le_of_eq hz
    -- f = (z-c)^m · g sur un voisinage de z (car sur `ball c (2R)` ouvert contenant z)
    have h_fac_nhds : f =ᶠ[𝓝 z] (fun w => (w - c) ^ m * g w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with w hw using h_fac w hw
    have h_log_congr : logDeriv f =ᶠ[𝓝 z] logDeriv (fun w => (w - c) ^ m * g w) :=
      logDeriv_congr_nhds h_fac_nhds
    have h_log_eq : logDeriv f z = logDeriv (fun w => (w - c) ^ m * g w) z :=
      h_log_congr.self_of_nhds
    rw [h_log_eq]
    -- dérivée logarithmique du produit (z-c)^m · g
    have h_pow_ne : (z - c) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hz_ne)
    have hg_ne_z : g z ≠ 0 := hg_ne z hz_cb
    have h_diff_pow : DifferentiableAt ℂ (fun w => (w - c) ^ m) z := by fun_prop
    have h_diff_g : DifferentiableAt ℂ g z := (hg z hz_cb).differentiableAt
    have h_mul := logDeriv_mul z h_pow_ne hg_ne_z h_diff_pow h_diff_g
    change logDeriv ((fun w => (w - c) ^ m) * g) z =
      (m : ℂ) * (z - c)⁻¹ + logDeriv g z
    rw [h_mul]
    have h_pow := logDeriv_fun_pow (f := fun w => w - c) (x := z) (by fun_prop) m
    rw [h_pow, logDeriv_sub_const]
  -- 2. Égalité des intégrales sur le cercle.
  have h_congr : circleIntegral (fun z => logDeriv f z) c R =
      circleIntegral (fun z => (m : ℂ) * (z - c)⁻¹ + logDeriv g z) c R := by
    apply circleIntegral.integral_congr hR.le
    intro z hz
    exact h_log_pt z hz
  rw [h_congr]
  -- 3. Linéarité.
  have h_add : circleIntegral (fun z => (m : ℂ) * (z - c)⁻¹ + logDeriv g z) c R =
      circleIntegral (fun z => (m : ℂ) * (z - c)⁻¹) c R + circleIntegral (fun z => logDeriv g z) c R := by
    apply circleIntegral.integral_add
    · apply ContinuousOn.circleIntegrable hR.le
      have hz_ne' : ∀ z ∈ Metric.sphere c R, z - c ≠ 0 := by
        intro z hz
        exact sub_ne_zero.mpr (by
          intro h; rw [h, Metric.mem_sphere, dist_self] at hz; linarith)
      exact (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ hz_ne'))
    · apply ContinuousOn.circleIntegrable hR.le
      -- `logDeriv g = deriv g / g` est continue sur la sphère (g analytique, g ≠ 0 sur le disque).
      have hg_cont_sph : ContinuousOn (logDeriv g) (Metric.sphere c R) := by
        change ContinuousOn (fun z => deriv g z / g z) (Metric.sphere c R)
        exact ContinuousOn.div
          ((AnalyticOnNhd.deriv hg).continuousOn.mono Metric.sphere_subset_closedBall)
          (hg.continuousOn.mono Metric.sphere_subset_closedBall)
          (fun z hz => hg_ne z (Metric.sphere_subset_closedBall hz))
      exact hg_cont_sph
  rw [h_add]
  -- 4. Sortir le scalaire m.
  have h_smul : circleIntegral (fun z => (m : ℂ) * (z - c)⁻¹) c R =
      (m : ℂ) * circleIntegral (fun z => (z - c)⁻¹) c R := by
    change circleIntegral (fun z => (m : ℂ) • (z - c)⁻¹) c R =
      (m : ℂ) • circleIntegral (fun z => (z - c)⁻¹) c R
    exact circleIntegral.integral_smul (a := (m : ℂ)) (f := fun z => (z - c)⁻¹) (c := c) (R := R)
  rw [h_smul]
  -- 5. Indice : ∮ (z-c)⁻¹ = 2πi.
  rw [circleIntegral_inv_sub_eq_two_pi_I c hR]
  -- 6. La partie g : ∮ logDeriv g = 0.
  rw [circleIntegral_logDeriv_eq_zero_of_ne_zero hR.le hg hg_ne]
  -- 7. Anneau commutatif.
  ring

/-- **Contraposée du principe de l'argument** : si `∮_{C(c,R)} f'/f ≠ 0` et `f` ne s'annule pas
sur le cercle, alors `f` a un zéro dans le disque ouvert `ball c R`. C'est le maillon qui, dans
Hurwitz, force `fₙ` à avoir un zéro dès que son intégrale de dérivée logarithmique est non nulle. -/
theorem exists_zero_of_circleIntegral_logDeriv_ne_zero
    {c : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    (h_sphere : ∀ z ∈ Metric.sphere c R, f z ≠ 0)
    (h : circleIntegral (fun z => logDeriv f z) c R ≠ 0) :
    ∃ z ∈ Metric.ball c R, f z = 0 := by
  by_contra h_no_zero
  have h_no_zero_pt : ∀ z ∈ Metric.ball c R, f z ≠ 0 := by
    intro z hz hfz
    exact h_no_zero ⟨z, hz, hfz⟩
  have h_no_zero_closed : ∀ z ∈ Metric.closedBall c R, f z ≠ 0 := by
    intro z hz
    by_cases hz_ball : z ∈ Metric.ball c R
    · exact h_no_zero_pt z hz_ball
    · have hz_sphere : z ∈ Metric.sphere c R := by
        rw [Metric.mem_closedBall] at hz
        rw [Metric.mem_ball] at hz_ball
        rw [Metric.mem_sphere]
        exact le_antisymm hz (not_lt.mp hz_ball)
      exact h_sphere z hz_sphere
  exact h (circleIntegral_logDeriv_eq_zero_of_ne_zero hR.le hf h_no_zero_closed)
