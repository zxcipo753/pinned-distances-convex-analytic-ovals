import RationalParitySplit
import RationalBisector
import RationalInduction

/-! Half the number of sites, on average, in the rational plane. -/
namespace RationalHalf
open Finset RationalBisector
abbrev distanceCount (p : Point) (S : Finset Point) : ℕ :=
  ((S.erase p).image (squaredDistance p)).card

private theorem ordered_split (S : Finset Point) (hs : 1 < S.card) :
    ∃ A B : Finset Point, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      A ∪ B = S ∧ B.card ≤ A.card ∧
      ∀ p ∈ S, ∀ x ∈ A, ∀ y ∈ B, squaredDistance p x ≠ squaredDistance p y := by
  obtain ⟨A,B,ha,hb,hd,he,hf⟩ := RationalParitySplit.exists_split S hs
  by_cases h : B.card ≤ A.card
  · exact ⟨A,B,ha,hb,hd,he,h,hf⟩
  · exact ⟨B,A,hb,ha,hd.symm,(Finset.union_comm ..).trans he,(le_of_not_ge h),
      fun p hp x hx y hy => (hf p hp y hy x hx).symm⟩

theorem sum_squared_distance_counts {S : Finset Point} (hS : NoThreeCollinear S)
    (hn : 2 ≤ S.card) :
    S.card^2 ≤ 2*∑ p ∈ S, distanceCount p S := by
  change S.card^2 ≤ 2*RationalShells.lists squaredDistance S S
  generalize he : S.card = n at *
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases htwo : n = 2
    · rw [← he]
      exact RationalShells.two squaredDistance S (he.trans htwo)
    have hs : 1 < S.card := by omega
    obtain ⟨A,B,ha,hb,hd,heq,hba,hsep⟩ := ordered_split S hs
    subst S
    have hc := Finset.card_union_of_disjoint hd
    have bpos := Finset.card_pos.mpr hb
    have has : 2 ≤ A.card := by omega
    have hi := ih A.card (by omega) (S := A)
      (noThreeCollinear_mono hS Finset.subset_union_left) rfl has
    rw [← he]
    exact RationalShells.step squaredDistance hd hb hba hsep
      (fun _ _ _ _ hxy => bisector_card_le_two hS hxy) hi

theorem exists_pin_ceiling_half {S : Finset Point} (hS : NoThreeCollinear S)
    (hn : 2 ≤ S.card) :
    ∃ p ∈ S, (S.card+1)/2 ≤ distanceCount p S :=
  RationalShells.exists_pin squaredDistance S hn (sum_squared_distance_counts hS hn)

#print axioms sum_squared_distance_counts
#print axioms exists_pin_ceiling_half
end RationalHalf
