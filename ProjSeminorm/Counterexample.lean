/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
import ProjSeminorm.Basic

/-!
# Counterexample Investigation: Projective Seminorm Cross Property

## The Question

Over a general `NontriviallyNormedField 𝕜`, does the projective seminorm satisfy the
cross property `π(⨂ m_i) = ∏ ‖m_i‖` unconditionally, or is the `h_bidual` hypothesis
(isometric bidual embedding) genuinely necessary?

## Answer

**The cross property is false in general; some hypothesis is necessary.**
A counterexample over `ℚ₂` in dimension 2 is formalized in
`ProjSeminorm/CrossPropertyFails.lean`
(`ProjSeminorm.CrossPropertyFails.cross_property_fails` and
`ProjSeminorm.CrossPropertyFails.not_unconditional_cross_property`).

This file is documentation only. An earlier version of it concluded that no
finite-dimensional counterexample could exist and that the only doubtful case was
non-spherically-complete fields such as `ℂ_p`. Both conclusions were wrong; see
"What the earlier analysis got wrong" below.

## Analysis by case

### 1. `ℝ` and `ℂ` with the usual absolute value

The cross property holds unconditionally. The Hahn-Banach theorem guarantees isometric
bidual embedding (`inclusionInDoubleDualLi`), making `h_bidual` automatic.
This is formalized in `ProjSeminorm/RCLike.lean` as `projectiveSeminorm_tprod`.

### 2. Ultrametric norms over complete non-archimedean fields

If the *spaces* carry ultrametric norms, the cross property holds, with no assumption of
spherical completeness. This is `projectiveSeminorm_tprod_ultrametric` in
`ProjSeminorm/SchneiderReduction.lean`, following Schneider's ε-orthogonal bases. It is
formalized for finite-dimensional factors.

### 3. `ℓ¹`-type norms over any field

If each factor has a basis `b` with `‖v‖ = ∑ j, ‖b.coord j v‖ * ‖b j‖`, the cross property
holds over any nontrivially normed field: `projectiveSeminorm_tprod_l1` in
`ProjSeminorm/L1CrossProperty.lean`. Here `h_bidual` can fail (not formalized: for the norm
`‖(x, y)‖ = |x| + |y|` on `ℚ_p²` every functional `f` satisfies `|f (1, 1)| ≤ ‖f‖`, while
`‖(1, 1)‖ = 2`), so `h_bidual` is sufficient but not necessary.

### 4. Non-ultrametric norms over non-archimedean fields: the cross property can fail

mathlib's `NormedSpace` over `ℚ_p` only asks for the ordinary triangle inequality, so a norm
on a `ℚ_p`-vector space need not be ultrametric. In this regime the cross property fails.

Let `E := ℓ¹(ℚ₂³) / span{(1,1,1)}` with the quotient norm, `a`, `b` the images of the first
two basis vectors, and `v := a + 2 • b`. Then `‖v‖ = 3/2`, but

  `v ⊗ v = -(a ⊗ a) + 2 • (b ⊗ b) + 2 • ((a + b) ⊗ (a + b))`

and `a`, `b`, `a + b` all have norm `≤ 1`, so `π(v ⊗ v) ≤ 1 + 1/2 + 1/2 = 2 < 9/4 = ‖v‖²`.

The same construction with `v = a + p • b` works over `ℚ_p` for every prime `p`
(`‖v‖ = 1 + 1/p`, cost `1 + 2/p`); only `p = 2` is formalized.

### 5. Archimedean fields with a non-standard absolute value

`ℝ` or `ℂ` with the norm `|x|^p`, `0 < p < 1`, is also a `NontriviallyNormedField`. Normed
spaces over it are the `p`-normed (`p`-convex) quasi-Banach spaces, and the projective
seminorm becomes the `p`-projective tensor quasi-norm. N. J. Kalton, *An example in the
theory of bilinear maps* (Canad. Math. Bull. 25 (1982), 377–379) gives a `p`-convex
quasi-Banach space `E` such that every continuous bilinear map `E × E → F` into a `p`-convex
quasi-Banach space `F` is zero. Read in the present setting this makes the projective
seminorm vanish identically on `E ⊗ E`. (This translation is ours and is not formalized.)

## What the earlier analysis got wrong

* **"Over `ℚ_p`, Ingleton's theorem gives Hahn-Banach, so `h_bidual` is automatic."**
  Ingleton's theorem concerns non-archimedean (ultrametric) normed spaces over spherically
  complete fields. It says nothing about norms that only satisfy the ordinary triangle
  inequality, and for those norming functionals need not exist even over `ℚ_p`.
* **"In finite dimensions `h_bidual` always holds, so any counterexample must be
  infinite-dimensional."** False for the same reason: the counterexample above is
  2-dimensional, and `h_bidual` already fails for the `ℓ¹` norm on `ℚ_p²`.
* **"The only doubtful case is non-spherically-complete fields such as `ℂ_p`."**
  Spherical completeness is not the relevant dividing line. What matters is whether the
  norms on the spaces are ultrametric.

## The ultrametric "max" definition (Schneider)

Schneider's *Nonarchimedean Functional Analysis* (Springer, 2002), Proposition 17.4,
proves multiplicativity for the **ultrametric projective norm**:

  `π_max(x) = inf { max_j ∏_i ‖m_j(i)‖ : x = ∑_j ⨂_i m_j(i) }`

This uses `max` instead of `∑` and assumes ultrametric norms on the spaces.
mathlib's `projectiveSeminorm` uses `∑`:

  `π(x) = inf { ∑_j ∏_i ‖m_j(i)‖ : x = ∑_j ⨂_i m_j(i) }`

For ultrametric norms the `∑` version is also multiplicative on pure tensors (case 2 above).

## Conclusion

The `h_bidual` hypothesis of `projectiveSeminorm_tprod_of_bidual_iso` cannot simply be
removed. For mathlib, the result with `h_bidual` and its `RCLike` corollary are the right
statements. Which exact condition on the norms characterizes the cross property is open.

## References

1. Ryan, *Introduction to Tensor Products of Banach Spaces* (Springer, 2002)
2. Defant & Floret, *Tensor Norms and Operator Ideals* (North-Holland/Elsevier, 1992)
3. Schneider, *Nonarchimedean Functional Analysis* (Springer, 2002), Prop 17.4
4. Ingleton, "The Hahn-Banach theorem for non-Archimedean-valued fields",
   Proc. Cambridge Philos. Soc. 48 (1952), 41–45
5. Perez-Garcia & Schikhof, *Locally Convex Spaces over Non-Archimedean Valued Fields*
   (Cambridge, 2010)
6. Kalton, "An example in the theory of bilinear maps",
   Canad. Math. Bull. 25 (1982), 377–379
-/

-- This file is documentation only. No formal Lean content beyond the import.
-- The formal counterexample is in `ProjSeminorm/CrossPropertyFails.lean`.
