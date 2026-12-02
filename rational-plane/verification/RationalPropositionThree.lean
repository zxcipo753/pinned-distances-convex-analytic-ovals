import RationalEqualityCard

/-! Proposition 3 for ordinary Euclidean distances on rational planar sites. -/
namespace RationalPropositionThree

open RationalBisector RationalEuclidean RationalPinnedDistances
open scoped Classical

private theorem dist_eq_iff (p x y : Point) :
    dist (embed p) (embed x) = dist (embed p) (embed y) ↔
    squaredDistance p x = squaredDistance p y := by
  constructor
  · intro h
    have hsq := congrArg (fun t : ℝ => t^2) h
    simp only [dist_sq] at hsq
    exact_mod_cast hsq
  · intro h
    have hsq : dist (embed p) (embed x)^2 = dist (embed p) (embed y)^2 := by
      rw [dist_sq, dist_sq, h]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

private theorem cross_shells {X Y : Finset Point}
    (h : ∀ p ∈ X, ∀ s ∈ Y.image (squaredDistance p),
      (Y.filter fun x => squaredDistance p x = s).card = 2) :
    ∀ p ∈ X, ∀ r ∈ Y.image (fun y => dist (embed p) (embed y)),
      (Y.filter fun x => dist (embed p) (embed x) = r).card = 2 := by
  intro p hp r hr
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
  simpa only [dist_eq_iff] using h p hp _ (Finset.mem_image_of_mem _ hy)

/-- For all extremal sets of at least two sites the cardinality is a power of two.
For a split with separated distance lists above the base case, both halves are
extremal, all occupied cross distances occur twice, and every pair in either
half has exactly two bisector witnesses in the original set. -/
theorem proposition_three {P : Finset Point} (hp : NoThreeCollinear P)
    (hn : 2 ≤ P.card)
    (he : 2 * (∑ p ∈ P, count P p) = P.card ^ 2) :
    (∃ k : ℕ, P.card = 2 ^ k) ∧
    (∀ (A B : Finset Point), P = A ∪ B → Disjoint A B → A.Nonempty → B.Nonempty →
      4 ≤ P.card →
      (∀ p ∈ P, ∀ x ∈ A, ∀ y ∈ B, squaredDistance p x ≠ squaredDistance p y) →
      A.card = B.card ∧ A.card = P.card / 2 ∧
      2 * (∑ p ∈ A, count A p) = A.card ^ 2 ∧
      2 * (∑ p ∈ B, count B p) = B.card ^ 2 ∧
      (∀ p ∈ A, ∀ r ∈ B.image (fun y => dist (embed p) (embed y)),
        (B.filter fun x => dist (embed p) (embed x) = r).card = 2) ∧
      (∀ p ∈ B, ∀ r ∈ A.image (fun y => dist (embed p) (embed y)),
        (A.filter fun x => dist (embed p) (embed x) = r).card = 2) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y →
        (P.filter fun p => dist (embed p) (embed x) = dist (embed p) (embed y)).card = 2) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y →
        (P.filter fun p => dist (embed p) (embed x) = dist (embed p) (embed y)).card = 2)) := by
  refine ⟨RationalEqualityCard.equality_card_is_power_of_two hp hn he, ?_⟩
  intro A B hP hd ha hb hsize hsep
  subst P
  have hcounts := he
  simp only [count, card_dist_image_eq] at hcounts
  obtain ⟨hbal, heA, heB, hBA, hAB, hwA, hwB⟩ :=
    RationalEqualityCounts.split_rigidity hd ha hb (by omega) hp hsep hcounts
  have hcard := Finset.card_union_of_disjoint hd
  refine ⟨hbal, by omega, ?_, ?_, cross_shells hAB, cross_shells hBA, ?_, ?_⟩
  · simpa only [count, card_dist_image_eq, RationalShells.lists] using heA
  · simpa only [count, card_dist_image_eq, RationalShells.lists] using heB
  · simpa only [dist_eq_iff] using hwA
  · simpa only [dist_eq_iff] using hwB

#print axioms proposition_three
end RationalPropositionThree
