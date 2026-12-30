/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
import ProjSeminorm.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic

/-!
# The Cross Property fails over `ℚ₂` in dimension 2

This file gives a counterexample to the unconditional Cross Property
`projectiveSeminorm (⨂ₜ i, m i) = ∏ i, ‖m i‖`, showing that the hypothesis `h_bidual` of
`projectiveSeminorm_tprod_of_bidual_iso` cannot simply be dropped over a general
`NontriviallyNormedField`.

## The example

Let `E := ℓ¹(ℚ₂³) / span{(1,1,1)}` with the quotient norm. This is a 2-dimensional normed space
over `ℚ₂`; concretely `E ≅ ℚ₂²` with `‖(x, y)‖ = inf_t (|x - t| + |y - t| + |t|)`, i.e. the
largest norm for which `e₁`, `e₂` and `e₁ + e₂` all have norm `≤ 1`. The norm is **not**
ultrametric, so neither Ingleton's Hahn–Banach theorem nor the Schneider reduction applies.

Write `a`, `b` for the images of the first two basis vectors and `v := a + 2 • b`. Then:

* `‖v‖ ≥ 3/2` (`norm_v_ge`): for every representative `(1 + t, 2 + t, t)` of `v`, three uses of
  the ultrametric inequality *in the field* give `|1 + t| + |2 + t| + |t| ≥ 3/2` (`key`).
* `v ⊗ v = -(a ⊗ a) + 2 • (b ⊗ b) + 2 • ((a + b) ⊗ (a + b))` (`tensor_identity`), and each of
  `a`, `b`, `a + b` has norm `≤ 1`, so this representation costs `|-1| + |2| + |2| = 2`.

Hence `projectiveSeminorm (v ⊗ v) ≤ 2 < 9/4 ≤ ‖v‖ * ‖v‖`.

The mechanism: `E` has three "cheap" directions in a 2-dimensional space, so representations
are not unique, and in a non-archimedean field a small coefficient can be absorbed into a
larger one at no cost (`|1 + 2| = |1|`). The product representation
`(a + 2b) ⊗ (a + 2b)` pays for the cross terms `2 • (a ⊗ b + b ⊗ a)`; rewriting them as
`2 • ((a + b) ⊗ (a + b) - a ⊗ a - b ⊗ b)` lets them be absorbed.

## Main results

* `ProjSeminorm.CrossPropertyFails.cross_property_fails`: the strict inequality above.
* `ProjSeminorm.CrossPropertyFails.not_unconditional_cross_property`: the unconditional
  Cross Property over all nontrivially normed fields is false.
-/

open scoped TensorProduct BigOperators
open PiTensorProduct

noncomputable section

namespace ProjSeminorm.CrossPropertyFails

/-- `ℓ¹(ℚ₂³)`. -/
abbrev M : Type := PiLp 1 (fun _ : Fin 3 => ℚ_[2])

/-- The diagonal vector `(1, 1, 1)`. -/
def u : M := WithLp.toLp 1 ![1, 1, 1]

/-- The first standard basis vector of `ℓ¹(ℚ₂³)`. -/
def e₁ : M := WithLp.toLp 1 ![1, 0, 0]

/-- The second standard basis vector of `ℓ¹(ℚ₂³)`. -/
def e₂ : M := WithLp.toLp 1 ![0, 1, 0]

/-- The third standard basis vector of `ℓ¹(ℚ₂³)`. -/
def e₃ : M := WithLp.toLp 1 ![0, 0, 1]

/-- The diagonal line in `ℓ¹(ℚ₂³)`. -/
abbrev S : Submodule ℚ_[2] M := Submodule.span ℚ_[2] {u}

/-- `E = ℓ¹(ℚ₂³) / diagonal`, with the quotient norm. -/
abbrev E : Type := M ⧸ S

/-- The image of `e₁` in `E`. -/
def a : E := Submodule.Quotient.mk e₁

/-- The image of `e₂` in `E`. -/
def b : E := Submodule.Quotient.mk e₂

/-- The vector whose tensor square violates the Cross Property. -/
def v : E := a + (2 : ℚ_[2]) • b

/-! ### Norms in `ℚ₂` and `ℓ¹(ℚ₂³)` -/

lemma norm_two : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
  have h := Padic.norm_p (p := 2)
  simpa using h

lemma norm_e₁ : ‖e₁‖ = 1 := by
  simp [e₁, PiLp.norm_eq_of_L1, Fin.sum_univ_three]

lemma norm_e₂ : ‖e₂‖ = 1 := by
  simp [e₂, PiLp.norm_eq_of_L1, Fin.sum_univ_three]

lemma norm_e₃ : ‖e₃‖ = 1 := by
  simp [e₃, PiLp.norm_eq_of_L1, Fin.sum_univ_three]

/-- The whole content of the lower bound: three applications of the ultrametric inequality
in the *field* `ℚ₂`. -/
lemma key (t : ℚ_[2]) : (3 : ℝ) / 2 ≤ ‖1 + t‖ + ‖2 + t‖ + ‖t‖ := by
  have h1 : (1 : ℝ) ≤ max ‖1 + t‖ ‖t‖ := by
    have h := Padic.nonarchimedean (1 + t) (-t)
    rwa [add_neg_cancel_right, norm_one, norm_neg] at h
  have h2 : (1 : ℝ) / 2 ≤ max ‖2 + t‖ ‖t‖ := by
    have h := Padic.nonarchimedean (2 + t) (-t)
    rwa [add_neg_cancel_right, norm_two, norm_neg] at h
  have h3 : (1 : ℝ) ≤ max ‖2 + t‖ ‖1 + t‖ := by
    have h := Padic.nonarchimedean (2 + t) (-(1 + t))
    have e : (2 + t) + -(1 + t) = (1 : ℚ_[2]) := by ring
    rwa [e, norm_one, norm_neg] at h
  have n1 := norm_nonneg (1 + t)
  have n2 := norm_nonneg (2 + t)
  have n3 := norm_nonneg t
  rcases le_max_iff.mp h1 with p | p <;> rcases le_max_iff.mp h2 with q | q <;>
    rcases le_max_iff.mp h3 with r | r <;> linarith

/-- Every representative of `v` in `ℓ¹(ℚ₂³)` has norm at least `3/2`. -/
lemma norm_rep_ge (t : ℚ_[2]) : (3 : ℝ) / 2 ≤ ‖e₁ + (2 : ℚ_[2]) • e₂ + t • u‖ := by
  have h := key t
  rw [PiLp.norm_eq_of_L1]
  simpa [e₁, e₂, u, Fin.sum_univ_three] using h

/-! ### Norms in the quotient `E` -/

lemma norm_a_le : ‖a‖ ≤ 1 := (Submodule.Quotient.norm_mk_le S e₁).trans_eq norm_e₁

lemma norm_b_le : ‖b‖ ≤ 1 := (Submodule.Quotient.norm_mk_le S e₂).trans_eq norm_e₂

/-- `a + b` is the image of `-e₃`, so it also has norm at most `1`. -/
lemma norm_ab_le : ‖a + b‖ ≤ 1 := by
  have h : a + b = Submodule.Quotient.mk (-e₃) := by
    rw [a, b, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
    refine Submodule.mem_span_singleton.mpr ⟨1, ?_⟩
    ext i
    fin_cases i <;> simp [u, e₁, e₂, e₃]
  rw [h]
  exact (Submodule.Quotient.norm_mk_le S _).trans_eq (by rw [norm_neg, norm_e₃])

/-- `‖v‖ ≥ 3/2`: every representative of `v` has `ℓ¹`-norm at least `3/2`. -/
lemma norm_v_ge : (3 : ℝ) / 2 ≤ ‖v‖ := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨m, hm, hlt⟩ := Submodule.Quotient.norm_mk_lt v (ε := 3 / 2 - ‖v‖) (by linarith)
  have hv : v = Submodule.Quotient.mk (e₁ + (2 : ℚ_[2]) • e₂) := by
    simp [v, a, b]
  rw [hv, Submodule.Quotient.eq] at hm
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
  have hm' : m = e₁ + (2 : ℚ_[2]) • e₂ + t • u := by rw [ht]; abel
  have h := norm_rep_ge t
  rw [← hm'] at h
  linarith

/-! ### The tensor identity -/

/-- The pure tensor `x ⊗ y` in `E ⊗ E`, as a `PiTensorProduct` over `Fin 2`. -/
def T (x y : E) : ⨂[ℚ_[2]] _ : Fin 2, E := tprod ℚ_[2] (![x, y] : Fin 2 → E)

lemma upd0 (x y z : E) : Function.update (![x, y] : Fin 2 → E) 0 z = ![z, y] := by
  funext i
  fin_cases i <;> simp

lemma upd1 (x y z : E) : Function.update (![x, y] : Fin 2 → E) 1 z = ![x, z] := by
  funext i
  fin_cases i <;> simp

lemma T_add_left (x x' y : E) : T (x + x') y = T x y + T x' y := by
  have h := (tprod ℚ_[2] (s := fun _ : Fin 2 => E)).map_update_add ![x, y] 0 x x'
  simpa only [upd0, T] using h

lemma T_add_right (x y y' : E) : T x (y + y') = T x y + T x y' := by
  have h := (tprod ℚ_[2] (s := fun _ : Fin 2 => E)).map_update_add ![x, y] 1 y y'
  simpa only [upd1, T] using h

lemma T_smul_left (c : ℚ_[2]) (x y : E) : T (c • x) y = c • T x y := by
  have h := (tprod ℚ_[2] (s := fun _ : Fin 2 => E)).map_update_smul ![x, y] 0 c x
  simpa only [upd0, T] using h

lemma T_smul_right (c : ℚ_[2]) (x y : E) : T x (c • y) = c • T x y := by
  have h := (tprod ℚ_[2] (s := fun _ : Fin 2 => E)).map_update_smul ![x, y] 1 c y
  simpa only [upd1, T] using h

/-- `v ⊗ v = -(a ⊗ a) + 2 (b ⊗ b) + 2 ((a+b) ⊗ (a+b))`. -/
lemma tensor_identity :
    T v v = (-1 : ℚ_[2]) • T a a + (2 : ℚ_[2]) • T b b + (2 : ℚ_[2]) • T (a + b) (a + b) := by
  simp only [v, T_add_left, T_add_right, T_smul_left, T_smul_right]
  module

/-! ### The projective seminorm of `v ⊗ v` -/

lemma proj_T_le (x y : E) : projectiveSeminorm (T x y) ≤ ‖x‖ * ‖y‖ := by
  have h := projectiveSeminorm_tprod_le (𝕜 := ℚ_[2]) (![x, y] : Fin 2 → E)
  simpa [T, Fin.prod_univ_two] using h

lemma proj_T_le_one {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : projectiveSeminorm (T x y) ≤ 1 :=
  (proj_T_le x y).trans (mul_le_one₀ hx (norm_nonneg y) hy)

/-- The three-term representation of `v ⊗ v` costs `1 + 1/2 + 1/2 = 2`. -/
theorem proj_vv_le : projectiveSeminorm (T v v) ≤ 2 := by
  rw [tensor_identity]
  have h1 := proj_T_le_one norm_a_le norm_a_le
  have h2 := proj_T_le_one norm_b_le norm_b_le
  have h3 := proj_T_le_one norm_ab_le norm_ab_le
  have s1 : projectiveSeminorm ((-1 : ℚ_[2]) • T a a) = 1 * projectiveSeminorm (T a a) := by
    rw [map_smul_eq_mul, norm_neg, norm_one]
  have s2 : projectiveSeminorm ((2 : ℚ_[2]) • T b b) = 1 / 2 * projectiveSeminorm (T b b) := by
    rw [map_smul_eq_mul, norm_two]
  have s3 : projectiveSeminorm ((2 : ℚ_[2]) • T (a + b) (a + b))
      = 1 / 2 * projectiveSeminorm (T (a + b) (a + b)) := by
    rw [map_smul_eq_mul, norm_two]
  have t1 := map_add_le_add projectiveSeminorm
    ((-1 : ℚ_[2]) • T a a + (2 : ℚ_[2]) • T b b) ((2 : ℚ_[2]) • T (a + b) (a + b))
  have t2 := map_add_le_add projectiveSeminorm ((-1 : ℚ_[2]) • T a a) ((2 : ℚ_[2]) • T b b)
  linarith

/-- **The Cross Property fails over `ℚ₂`**: a pure tensor whose projective seminorm is strictly
smaller than the product of the norms of its factors. -/
theorem cross_property_fails :
    projectiveSeminorm (⨂ₜ[ℚ_[2]] i, (![v, v] : Fin 2 → E) i)
      < ∏ i, ‖(![v, v] : Fin 2 → E) i‖ := by
  have h1 : projectiveSeminorm (T v v) ≤ 2 := proj_vv_le
  have h2 := norm_v_ge
  have h3 : ∏ i, ‖(![v, v] : Fin 2 → E) i‖ = ‖v‖ * ‖v‖ := by
    simp [Fin.prod_univ_two]
  rw [h3]
  calc projectiveSeminorm (⨂ₜ[ℚ_[2]] i, (![v, v] : Fin 2 → E) i) ≤ 2 := h1
    _ < 3 / 2 * (3 / 2) := by norm_num
    _ ≤ ‖v‖ * ‖v‖ := by gcongr

/-- The hypothesis `h_bidual` cannot simply be dropped: the unconditional Cross Property over
all nontrivially normed fields is false. -/
theorem not_unconditional_cross_property :
    ¬ ∀ (𝕜 : Type) [NontriviallyNormedField 𝕜] (ι : Type) [Fintype ι] (F : ι → Type)
        [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)] (m : Π i, F i),
        projectiveSeminorm (⨂ₜ[𝕜] i, m i) = ∏ i, ‖m i‖ := by
  intro h
  have := h ℚ_[2] (Fin 2) (fun _ => E) (![v, v] : Fin 2 → E)
  exact absurd this (ne_of_lt cross_property_fails)

end ProjSeminorm.CrossPropertyFails
