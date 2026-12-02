import ShellCounts

/-! Counting distance lists and ordered pairs of equal labels, with the pin excluded. -/
namespace RationalShells
open Finset PinnedDistances
variable {V L : Type*} [DecidableEq V] [DecidableEq L]
variable (d : V → V → L)

def lists (X Y : Finset V) : ℕ := ∑ p ∈ X, ((Y.erase p).image (d p)).card

def visits (X Y : Finset V) : ℕ := ∑ p ∈ X, (Y.erase p).card

def ties (X Y : Finset V) : ℕ :=
  ∑ p ∈ X, (orderedCollisions (Y.erase p) (d p)).card

theorem visits_same (X : Finset V) : visits X X = X.card * (X.card - 1) := by
  unfold visits
  rw [Finset.sum_congr rfl (fun p hp => Finset.card_erase_of_mem hp)]
  simp

theorem visits_disjoint {X Y : Finset V} (h : Disjoint X Y) :
    visits X Y = X.card * Y.card := by
  unfold visits
  have hh (p) (hp : p ∈ X) : Y.erase p = Y :=
    Finset.erase_eq_of_notMem (Finset.disjoint_left.mp h hp)
  rw [Finset.sum_congr rfl (fun p hp => congrArg Finset.card (hh p hp))]
  simp

theorem visits_targets {X Y : Finset V} (h : Y ⊆ X) :
    visits X Y = Y.card * (X.card - 1) := by
  classical
  have e : ∀ p ∈ X, (Y.erase p).card = ∑ y ∈ Y, if p ≠ y then 1 else 0 := by
    intro p hp
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext y
    simp [eq_comm, and_comm]
  unfold visits
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  have e' : ∀ y ∈ Y, (∑ p ∈ X, if p ≠ y then 1 else 0) = X.card - 1 := by
    intro y hy
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    have hf : X.filter (fun p => ¬ p = y) = X.erase y := by ext; simp [and_comm]
    rw [hf, Finset.card_erase_of_mem (h hy)]
  rw [Finset.sum_congr rfl e']
  simp

theorem twice_loss (X Y : Finset V) :
    2 * visits X Y ≤ 2 * lists d X Y + ties d X Y := by
  have h (p : V) :
      2 * (Y.erase p).card ≤ 2 * ((Y.erase p).image (d p)).card +
        (orderedCollisions (Y.erase p) (d p)).card := by
    have := twice_row_deficit_le (Y.erase p) (d p)
    have := Finset.card_image_le (s := Y.erase p) (f := d p)
    omega
  have := Finset.sum_le_sum (s := X) (fun p _ => h p)
  simpa only [lists, visits, ties, Finset.sum_add_distrib, ← Finset.mul_sum] using this

theorem cap {X Y : Finset V}
    (hw : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → (X.filter fun p => d p x = d p y).card ≤ 2) :
    ties d X Y ≤ 2 * (Y.card * (Y.card - 1)) := by
  classical
  have row (p : V) :
      (orderedCollisions (Y.erase p) (d p)).card ≤
        ∑ xy ∈ Y.offDiag, if d p xy.1 = d p xy.2 then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    apply Finset.card_le_card
    intro xy hxy
    simp only [orderedCollisions, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_erase] at hxy ⊢
    tauto
  unfold ties
  refine (Finset.sum_le_sum fun p (_ : p ∈ X) => row p).trans ?_
  rw [Finset.sum_comm]
  apply le_trans (Finset.sum_le_sum (g := fun _ => 2) ?_)
  · simp [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_comm]
  · intro xy hxy
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    exact hw _ hx _ hy hne

theorem lists_union_pins {A B : Finset V} (h : Disjoint A B) (Y : Finset V) :
    lists d (A ∪ B) Y = lists d A Y + lists d B Y := Finset.sum_union h

theorem ties_union_pins {A B : Finset V} (h : Disjoint A B) (Y : Finset V) :
    ties d (A ∪ B) Y = ties d A Y + ties d B Y := Finset.sum_union h

theorem lists_union_targets (X A B : Finset V)
    (h : ∀ p ∈ X, ∀ x ∈ A, ∀ y ∈ B, d p x ≠ d p y) :
    lists d X (A ∪ B) = lists d X A + lists d X B := by
  unfold lists
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have he : (A ∪ B).erase p = A.erase p ∪ B.erase p := by ext; simp; tauto
  rw [he, Finset.image_union, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro v hv h'v
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨y,hy,heq⟩ := Finset.mem_image.mp h'v
  exact h _ hp _ (Finset.mem_of_mem_erase hx) _ (Finset.mem_of_mem_erase hy) heq.symm

/-- A tangent bound for the second moment of the label multiplicities. -/
theorem weighted_moment (X Y : Finset V) (u v : ℕ) :
    2 * u * v * visits X Y ≤
      u^2 * lists d X Y + v^2 * (visits X Y + ties d X Y) := by
  classical
  have row (p : V) :
      2 * u * v * (Y.erase p).card ≤ u^2 * ((Y.erase p).image (d p)).card +
        v^2 * ((Y.erase p).card + (orderedCollisions (Y.erase p) (d p)).card) := by
    let s := Y.erase p
    let labels := s.image (d p)
    let k := fun q => (s.filter fun x => d p x = q).card
    have mass : ∑ q ∈ labels, k q = s.card := (Finset.card_eq_sum_card_image (f := d p) (s := s)).symm
    have col : ∑ q ∈ labels, ((s.filter fun x => d p x = q).offDiag).card =
        (orderedCollisions s (d p)).card := (orderedCollisions_card ..).symm
    have h (q : L) : 2*u*v*k q ≤ u^2 + v^2 * (k q +
        ((s.filter fun x => d p x = q).offDiag).card) := by
      rw [Finset.offDiag_card]
      change 2*u*v*k q ≤ u^2 + v^2 * (k q + (k q * k q - k q))
      have hkk : k q ≤ k q * k q := Nat.le_mul_self _
      rw [Nat.add_sub_of_le hkk]
      nlinarith [sq_nonneg ((u : ℤ) - (v : ℤ) * k q)]
    have hh := Finset.sum_le_sum (s := labels) (fun q _ => h q)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mass, col, Finset.sum_const,
      smul_eq_mul] at hh
    simpa [labels, s, Nat.mul_comm] using hh
  have hh := Finset.sum_le_sum (s := X) (fun p _ => row p)
  simpa only [visits, lists, ties, Finset.sum_add_distrib, ← Finset.mul_sum] using hh
end RationalShells
