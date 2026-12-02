import RationalHalf
import RationalEuclidean
import RationalOctagon

/-! Pinned distances in the usual real Euclidean metric on rational planar sites. -/
namespace RationalPinnedDistances
open RationalBisector RationalEuclidean
noncomputable section
open Classical in
noncomputable def count (S : Finset Point) (p : Point) : ℕ :=
  ((S.erase p).image fun x => dist (embed p) (embed x)).card

theorem average_half {S : Finset Point} (hS : NoThreeCollinear S) (hn : 2 ≤ S.card) :
    S.card^2 ≤ 2*∑ p ∈ S, count S p := by
  simpa only [count, card_dist_image_eq, RationalHalf.distanceCount] using
    RationalHalf.sum_squared_distance_counts hS hn

theorem exists_pin_ceiling_half {S : Finset Point} (hS : NoThreeCollinear S)
    (hn : 2 ≤ S.card) : ∃ p ∈ S, (S.card + 1)/2 ≤ count S p := by
  simpa only [count, card_dist_image_eq, RationalHalf.distanceCount] using
    RationalHalf.exists_pin_ceiling_half hS hn

theorem convex_polygon {S : Finset Point} (hn : 3 ≤ S.card)
    (hext : ∀ p ∈ S, embed p ∈ (convexHull ℝ (embed '' (S : Set Point))).extremePoints ℝ) :
    ∃ p ∈ S, S.card/2 ≤ count S p := by
  obtain ⟨p,hp,h⟩ := exists_pin_ceiling_half (noThreeCollinear_of_extreme hext) (by omega)
  exact ⟨p,hp,by omega⟩

theorem octagon_equality :
    2 * (∑ p ∈ RationalOctagon.sites, count RationalOctagon.sites p) =
      RationalOctagon.sites.card ^ 2 := by
  have h : ∀ p ∈ RationalOctagon.sites, count RationalOctagon.sites p = 4 := by
    intro p hp
    unfold count
    rw [card_dist_image_eq]
    exact RationalOctagon.four_distances p hp
  rw [Finset.sum_congr rfl h]
  simp [RationalOctagon.card_sites]
end
#print axioms average_half
#print axioms exists_pin_ceiling_half
#print axioms convex_polygon
#print axioms octagon_equality
end RationalPinnedDistances
