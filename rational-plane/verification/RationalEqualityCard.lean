import RationalEqualityCounts

/-! Repeated balanced splits of an extremal rational point set terminate at pairs. -/
namespace RationalEqualityCard
open RationalBisector RationalShells

private theorem card_pow_two {S : Finset Point} (hp : NoThreeCollinear S)
    (hn : 2 ≤ S.card) (he : 2 * lists squaredDistance S S = S.card ^ 2) :
    ∃ k : ℕ, S.card = 2 ^ k := by
  generalize hcard : S.card = n at *
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases htwo : n = 2
    · exact ⟨1, by simp [htwo]⟩
    obtain ⟨A, B, ha, hb, hd, hpart, hsep⟩ :=
      RationalParitySplit.exists_split S (by omega)
    subst S
    have hsize := Finset.card_union_of_disjoint hd
    have hparent : 3 ≤ (A ∪ B).card := by omega
    rw [← hcard] at he
    obtain ⟨hbal, hA, _⟩ := RationalEqualityCounts.split_rigidity hd ha hb hparent hp hsep he
    have hsmall : A.card < n := by omega
    have hbase : 2 ≤ A.card := by omega
    obtain ⟨k, hk⟩ := ih A.card hsmall (S := A)
      (noThreeCollinear_mono hp Finset.subset_union_left) rfl hbase hA
    exact ⟨k + 1, by rw [pow_succ, ← hk]; omega⟩

/-- Equality in the rational pinned-distance lower bound for the usual Euclidean metric
requires a power-of-two cardinality. -/
theorem equality_card_is_power_of_two {S : Finset Point} (hp : NoThreeCollinear S)
    (hn : 2 ≤ S.card) (he : 2 * (∑ p ∈ S, RationalPinnedDistances.count S p) = S.card ^ 2) :
    ∃ k : ℕ, S.card = 2 ^ k := by
  apply card_pow_two hp hn
  simpa only [RationalPinnedDistances.count, RationalEuclidean.card_dist_image_eq, lists]
    using he

#print axioms equality_card_is_power_of_two
end RationalEqualityCard
