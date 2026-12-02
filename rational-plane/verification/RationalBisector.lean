import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.LinearCombination

namespace RationalBisector

abbrev Point := ℚ × ℚ

def squaredDistance (p x : Point) : ℚ :=
  (p.1 - x.1)^2 + (p.2 - x.2)^2

/-- The determinant of the two differences from the first site is nonzero for
every triple of distinct members. -/
def NoThreeCollinear (S : Finset Point) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
    (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1) ≠ 0

theorem noThreeCollinear_mono {S T : Finset Point} (h : NoThreeCollinear S)
    (hTS : T ⊆ S) : NoThreeCollinear T :=
  fun a ha b hb c hc => h a (hTS ha) b (hTS hb) c (hTS hc)

private theorem orthogonal_of_equal_distances {a b x y : Point}
    (ha : squaredDistance a x = squaredDistance a y)
    (hb : squaredDistance b x = squaredDistance b y) :
    (b.1-a.1)*(x.1-y.1) + (b.2-a.2)*(x.2-y.2) = 0 := by
  unfold squaredDistance at ha hb
  linear_combination (ha-hb)/2

/-- At most two members of a set in general position lie on a perpendicular
bisector. The endpoints need not themselves be members of the set. -/
theorem bisector_card_le_two {S : Finset Point} (hS : NoThreeCollinear S)
    {x y : Point} (hxy : x ≠ y) :
    (S.filter (fun p => squaredDistance p x = squaredDistance p y)).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨haS,hae⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbS,hbe⟩ := Finset.mem_filter.mp hb
  obtain ⟨hcS,hce⟩ := Finset.mem_filter.mp hc
  have hdet := hS a haS b hbS c hcS hab hac hbc
  have hb' := orthogonal_of_equal_distances hae hbe
  have hc' := orthogonal_of_equal_distances hae hce
  have h₁ : ((b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1))*(x.1-y.1) = 0 := by
    linear_combination (c.2-a.2)*hb' - (b.2-a.2)*hc'
  have h₂ : ((b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1))*(x.2-y.2) = 0 := by
    linear_combination (b.1-a.1)*hc' - (c.1-a.1)*hb'
  exact hxy (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hdet))
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hdet)))

end RationalBisector
