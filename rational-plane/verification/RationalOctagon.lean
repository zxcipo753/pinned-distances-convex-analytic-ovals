import Mathlib.Tactic

/-! A strictly convex rational octagon realizing exactly four distances at every pin. -/

namespace RationalOctagon

def sites : Finset (ℚ × ℚ) :=
  {(5,0), (3,3), (0,5), (-3,3), (-5,0), (-3,-3), (0,-5), (3,-3)}

def sqDist (p x : ℚ × ℚ) : ℚ := (p.1-x.1)^2+(p.2-x.2)^2

def positiveRow (p : ℚ × ℚ) : Finset ℚ :=
  (sites.erase p).image (sqDist p)

def dot (p x : ℚ × ℚ) : ℚ := p.1*x.1+p.2*x.2

def orient (p q r : ℚ × ℚ) : ℚ :=
  (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem card_sites : sites.card = 8 := by decide +kernel

theorem distances_at_each_site : ∀ p ∈ sites,
    positiveRow p = if p.1 = 0 ∨ p.2 = 0 then {13,50,73,100} else {13,36,72,73} := by
  decide +kernel

theorem four_distances : ∀ p ∈ sites, (positiveRow p).card = 4 := by decide +kernel

theorem distances_positive : ∀ p ∈ sites, ∀ d ∈ positiveRow p, 0 < d := by decide +kernel

theorem no_three_collinear : ∀ p ∈ sites, ∀ q ∈ sites, ∀ r ∈ sites,
    p ≠ q → p ≠ r → q ≠ r → orient p q r ≠ 0 := by decide +kernel

/-- At each site p the linear functional x ↦ p·x has its strict unique maximum at p. -/
theorem strict_support : ∀ p ∈ sites, ∀ q ∈ sites, q ≠ p → dot p q < dot p p := by decide +kernel

#print axioms card_sites
#print axioms distances_at_each_site
#print axioms four_distances
#print axioms distances_positive
#print axioms no_three_collinear
#print axioms strict_support

end RationalOctagon
