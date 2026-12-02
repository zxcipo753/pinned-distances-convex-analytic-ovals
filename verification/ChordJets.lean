import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squared-chord jets on a constant-speed curve

This file checks the differential identities and finite Taylor-jet algebra used
in the curvature test. The incidence estimates for subsets of ovals are separate
mathematical results.
-/

open scoped InnerProductSpace

namespace PinnedDistances

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Displacement through order four for a curve with derivatives v, a, j, s. -/
noncomputable def displacement (v a j s : E) (t : ℝ) : E :=
  t • v + (t^2 / 2) • a + (t^3 / 6) • j + (t^4 / 24) • s

/-- The difference of the two squared fourth-jet chords, including its
seventh-order term. Dividing by two gives the odd part of the squared chord. -/
theorem odd_squared_displacement (v a j s : E) (t : ℝ) :
    ‖displacement v a j s t‖ ^ 2 - ‖displacement v a j s (-t)‖ ^ 2 =
      2 * ⟪v, a⟫_ℝ * t^3 +
      (⟪v, s⟫_ℝ / 6 + ⟪a, j⟫_ℝ / 3) * t^5 +
      ⟪j, s⟫_ℝ / 36 * t^7 := by
  simp only [← real_inner_self_eq_norm_sq, displacement,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm v a, real_inner_comm v j, real_inner_comm v s,
    real_inner_comm a j, real_inner_comm a s, real_inner_comm j s]
  ring

private theorem derivative_of_constant_on {U : Set ℝ} (hU : IsOpen U)
    {x c d : ℝ} (hx : x ∈ U) {f : ℝ → ℝ}
    (h : ∀ y ∈ U, f y = c) (hd : HasDerivAt f d x) : d = 0 := by
  have hconst : HasDerivAt (fun _ : ℝ => c) d x := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (h y hy).symm
  exact hconst.unique (hasDerivAt_const x c)

/-- Three successive derivatives of squared speed yield the orthogonality
and the two higher-order identities used in the squared-chord expansion. -/
theorem constant_speed_derivatives {U : Set ℝ} (hU : IsOpen U)
    (v a j s : ℝ → E) (c : ℝ)
    (hv : ∀ x ∈ U, HasDerivAt v (a x) x)
    (ha : ∀ x ∈ U, HasDerivAt a (j x) x)
    (hj : ∀ x ∈ U, HasDerivAt j (s x) x)
    (hspeed : ∀ x ∈ U, ‖v x‖ ^ 2 = c) (x : ℝ) (hx : x ∈ U) :
    ⟪v x, a x⟫_ℝ = 0 ∧
    ⟪v x, j x⟫_ℝ + ⟪a x, a x⟫_ℝ = 0 ∧
    ⟪v x, s x⟫_ℝ + 3 * ⟪a x, j x⟫_ℝ = 0 := by
  have h₁ : ∀ y ∈ U, ⟪v y, a y⟫_ℝ = 0 := by
    intro y hy
    have eqn := derivative_of_constant_on hU hy
      (fun z hz => (real_inner_self_eq_norm_sq (v z)).trans (hspeed z hz))
      ((hv y hy).inner ℝ (hv y hy))
    rw [real_inner_comm (v y) (a y)] at eqn
    linarith only [eqn]
  have h₂ : ∀ y ∈ U, ⟪v y, j y⟫_ℝ + ⟪a y, a y⟫_ℝ = 0 := by
    intro y hy
    exact derivative_of_constant_on hU hy h₁ ((hv y hy).inner ℝ (ha y hy))
  have eqn := derivative_of_constant_on hU hx h₂
    (HasDerivAt.add ((hv x hx).inner ℝ (hj x hx)) ((ha x hx).inner ℝ (ha x hx)))
  rw [real_inner_comm (a x) (j x)] at eqn
  exact ⟨h₁ x hx, h₂ x hx, by linarith only [eqn]⟩

/-- The coefficient of t⁵ in the squared displacement is −⟪a,j⟫/12 under
the third differentiated constant-speed identity. -/
theorem quintic_coefficient (v a j s : E)
    (h : ⟪v, s⟫_ℝ + 3 * ⟪a, j⟫_ℝ = 0) :
    ⟪v, s⟫_ℝ / 12 + ⟪a, j⟫_ℝ / 6 = -⟪a, j⟫_ℝ / 12 := by
  linarith only [h]

end PinnedDistances

#print axioms PinnedDistances.odd_squared_displacement
#print axioms PinnedDistances.constant_speed_derivatives
#print axioms PinnedDistances.quintic_coefficient
