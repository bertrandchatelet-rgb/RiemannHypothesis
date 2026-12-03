import Mathlib
theorem t01 (x : Nat) : x + 0 = x := rfl
theorem t02 (x : Nat) : x · 0 = x := Nat.mul_zero x
theorem t03 (x : Nat) : x ⋅ 0 = x := Nat.mul_zero x
theorem t04 (x₀ : Nat) : x₀ = x₀ := rfl
theorem t05 (x₊ : Nat) : x₊ = x₊ := rfl
theorem t06 (x₋ : Nat) : x₋ = x₋ := rfl
theorem t07 (λ : Nat) : λ = λ := rfl
theorem t08 (𝜆 : Nat) : 𝜆 = 𝜆 := rfl
theorem t09 (x : ℕ) : x = x := rfl
theorem t10 (x : ℝ) : x = x := rfl
theorem t11 (α : Type) (S : α → Prop) : ∀ x, S x → S x := fun _ h => h
theorem t12 (x : ℕ) : x ≤ x := le_rfl
theorem t13 : (1 : ℕ) ≠ 0 := Nat.one_ne_zero
theorem t14 (x : ℝ) : x * 0 = 0 := mul_zero x
theorem t15 (x : ℕ) : x ^ 2 = x * x := pow_two x
