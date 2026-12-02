import Mathlib

/-!
# Loss of pinned distances and ordered isosceles triples

The row labels may be real distances or any other values admitting equality.
A row contains only the sites other than its pin. Both orders of a pair of
distinct sites with the same label are counted.
-/
namespace PinnedDistances

variable {α β : Type*} [DecidableEq β]

def orderedCollisions (S : Finset α) (label : α → β) : Finset (α × α) :=
  S.offDiag.filter fun xy => label xy.1 = label xy.2

theorem orderedCollisions_card (S : Finset α) (label : α → β) :
    (orderedCollisions S label).card =
      ∑ b ∈ S.image label, ((S.filter fun x => label x = b).offDiag).card := by
  have hmap : ((orderedCollisions S label : Finset (α × α)) : Set (α × α)).MapsTo
      (fun xy => label xy.1) (S.image label) := by
    intro xy hxy
    exact Finset.mem_image_of_mem label
      (Finset.mem_offDiag.mp (Finset.mem_filter.mp hxy).1).1
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro b _
  apply congrArg Finset.card
  ext xy
  simp only [orderedCollisions, Finset.mem_filter, Finset.mem_offDiag]
  grind

private theorem twice_size_le (k : ℕ) : 2*k ≤ 2 + (k*k-k) := by
  rcases k with _ | _ | k
  · decide
  · decide
  · have h : k+2 ≤ (k+2)*(k+2) := by nlinarith
    have he := Nat.sub_add_cancel h
    change 2*(k+2) ≤ 2+((k+2)*(k+2)-(k+2))
    nlinarith [Nat.zero_le (k*k)]

/-- Each missing distinct label costs at least two ordered collisions. -/
theorem twice_row_deficit_le (S : Finset α) (label : α → β) :
    2 * (S.card - (S.image label).card) ≤ (orderedCollisions S label).card := by
  have hsum := Finset.sum_le_sum (s := S.image label)
    (fun b _ => twice_size_le ((S.filter fun x => label x = b).card))
  simp only [← Finset.mul_sum, ← Finset.offDiag_card, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, ← orderedCollisions_card,
    ← Finset.card_eq_sum_card_image] at hsum
  omega

/-- Some pin loses at most the average number of ordered collisions divided
by two. The row (other sites) is allowed to depend on the pin. -/
theorem exists_pin_twice_deficit_le_total {ι : Type*}
    (pins : Finset ι) (hn : pins.Nonempty) (rows : ι → Finset α) (label : ι → α → β) :
    ∃ p ∈ pins, 2 * ((rows p).card - ((rows p).image (label p)).card) * pins.card ≤
      ∑ i ∈ pins, (orderedCollisions (rows i) (label i)).card := by
  let deficit (i : ι) := (rows i).card - ((rows i).image (label i)).card
  obtain ⟨p, hp, hmin⟩ := pins.exists_min_image deficit hn
  refine ⟨p, hp, ?_⟩
  calc
    2 * deficit p * pins.card = ∑ _i ∈ pins, 2 * deficit p := by
      simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ pins, (orderedCollisions (rows i) (label i)).card := by
      apply Finset.sum_le_sum
      intro i hi
      exact (Nat.mul_le_mul_left 2 (hmin i hi)).trans (twice_row_deficit_le (rows i) (label i))

end PinnedDistances

#print axioms PinnedDistances.orderedCollisions_card
#print axioms PinnedDistances.twice_row_deficit_le
#print axioms PinnedDistances.exists_pin_twice_deficit_le_total
