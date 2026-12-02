import RationalBisector
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Euclidean moments and the rational obstruction at an angle of 45 degrees. -/

namespace RationalEqualityGeometry
open RationalBisector

def dot (u v : Point) : ℚ := u.1 * v.1 + u.2 * v.2

def normSq (x : Point) : ℚ := dot x x

def xSum (S : Finset Point) : ℚ := ∑ x ∈ S, x.1
def ySum (S : Finset Point) : ℚ := ∑ x ∈ S, x.2
def secondMoment (S : Finset Point) : ℚ := ∑ x ∈ S, normSq x

private theorem expand_sum (p : Point) (S : Finset Point) :
    ∑ x ∈ S, squaredDistance p x =
      (S.card : ℚ) * normSq p - 2*p.1*xSum S - 2*p.2*ySum S + secondMoment S := by
  calc
    _ = ∑ x ∈ S, (normSq p - (2*p.1)*x.1 - (2*p.2)*x.2 + normSq x) := by
      apply Finset.sum_congr rfl
      intro x hx
      unfold squaredDistance normSq dot
      ring
    _ = _ := by
      simp [xSum, ySum, secondMoment, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, nsmul_eq_mul]

/-- For equal-size sets, equality of their sums of squared distances at three
noncollinear pins determines both coordinate sums and the second moment. -/
theorem moments_of_three_pins (A B : Finset Point) (a b c : Point)
    (hcard : A.card = B.card)
    (hdet : (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) ≠ 0)
    (ha : ∑ x ∈ A, squaredDistance a x = ∑ y ∈ B, squaredDistance a y)
    (hb : ∑ x ∈ A, squaredDistance b x = ∑ y ∈ B, squaredDistance b y)
    (hc : ∑ x ∈ A, squaredDistance c x = ∑ y ∈ B, squaredDistance c y) :
    xSum A = xSum B ∧ ySum A = ySum B ∧ secondMoment A = secondMoment B := by
  simp only [expand_sum, hcard] at ha hb hc
  have ab : (b.1-a.1)*(xSum A-xSum B) + (b.2-a.2)*(ySum A-ySum B) = 0 := by
    linear_combination (ha-hb)/2
  have ac : (c.1-a.1)*(xSum A-xSum B) + (c.2-a.2)*(ySum A-ySum B) = 0 := by
    linear_combination (ha-hc)/2
  have h₁ : ((b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1))*(xSum A-xSum B) = 0 := by
    linear_combination (c.2-a.2)*ab - (b.2-a.2)*ac
  have h₂ : ((b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1))*(ySum A-ySum B) = 0 := by
    linear_combination (b.1-a.1)*ac - (c.1-a.1)*ab
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hdet)
  have hy := sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hdet)
  rw [hx, hy] at ha
  exact ⟨hx, hy, add_left_cancel ha⟩

/-- If u,v are perpendicular rational vectors of equal nonzero length,
no rational w of the same length projects equally in absolute value on u and v. -/
theorem no_equal_radius_bisector (u v w : Point) (hn : normSq u ≠ 0)
    (huv : dot u v = 0) (hv : normSq v = normSq u) (hw : normSq w = normSq u) :
    (dot u w)^2 ≠ (dot v w)^2 := by
  intro hproj
  have gram : normSq w * (normSq u * normSq v - (dot u v)^2) =
      normSq v * (dot u w)^2 + normSq u * (dot v w)^2 -
        2 * dot u v * dot u w * dot v w := by
    unfold normSq dot
    ring
  rw [huv, hv, hw, ← hproj] at gram
  have eq : normSq u * ((normSq u)^2 - 2*(dot u w)^2) = 0 := by
    linear_combination gram
  have h := (mul_eq_zero.mp eq).resolve_left hn
  have sq : IsSquare (2 : ℚ) := by
    refine ⟨2 * dot u w / normSq u, ?_⟩
    field_simp
    nlinarith only [h]
  exact Nat.prime_two.not_isSquare (Rat.isSquare_natCast_iff.mp (by exact_mod_cast sq))

#print axioms moments_of_three_pins
#print axioms no_equal_radius_bisector

end RationalEqualityGeometry
