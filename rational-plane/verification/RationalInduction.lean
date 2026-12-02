import RationalShells

namespace RationalShells
open Finset
variable {V L : Type*} [DecidableEq V] [DecidableEq L] (d : V → V → L)

private theorem scalar {a b u m : ℕ} (ha : 0 < a) (hb : b ≤ a)
    (hu : a^2 ≤ 2*u)
    (hv : 2*(2*a)*b*(b*a) ≤ (2*a)^2*m + b^2*(b*a+2*u)) :
    a^2+b^2 ≤ 2*(u+m) := by
  zify at ha hb hu hv ⊢
  have hcoef : (0:ℤ) ≤ 4*(a:ℤ)^2 - 2*(b:ℤ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ (a:ℤ)+b by positivity),
      sq_nonneg (a:ℤ)]
  have h := mul_nonneg hcoef (sub_nonneg.mpr hu)
  have hk := mul_nonneg (show 0 ≤ 2*(a:ℤ)*(b:ℤ)^2 by positivity) (sub_nonneg.mpr hb)
  by_contra! bad
  have hh := mul_neg_of_pos_of_neg (show (0:ℤ) < 4*(a:ℤ)^2 by positivity) (sub_neg.mpr bad)
  nlinarith only [h,hv,hk,hh]

theorem step {A B : Finset V}
    (hdis : Disjoint A B) (hb : B.Nonempty) (hs : B.card ≤ A.card)
    (sep : ∀ p ∈ A ∪ B, ∀ x ∈ A, ∀ y ∈ B, d p x ≠ d p y)
    (hw : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y →
      ((A ∪ B).filter fun p => d p x = d p y).card ≤ 2)
    (ih : A.card^2 ≤ 2*lists d A A) :
    (A ∪ B).card^2 ≤ 2*lists d (A ∪ B) (A ∪ B) := by
  have aa := cap d (X := A ∪ B) (Y := A) (fun x hx y hy =>
    hw x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy))
  have bb := cap d (X := A ∪ B) (Y := B) (fun x hx y hy =>
    hw x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy))
  have za := twice_loss d A A
  rw [visits_same] at za
  rw [ties_union_pins d hdis] at aa
  have limited : ties d B A ≤ 2*lists d A A := by omega
  have zb := twice_loss d (A ∪ B) B
  rw [visits_targets Finset.subset_union_right, Finset.card_union_of_disjoint hdis] at zb
  have bn := Finset.card_pos.mpr hb
  have tar : A.card*B.card ≤ lists d (A ∪ B) B := by
    have one : 1 ≤ B.card := bn
    have e : A.card+B.card-1 = A.card+(B.card-1) := by omega
    rw [e,Nat.mul_add] at zb
    rw [Nat.mul_comm A.card]
    omega
  have zc := weighted_moment d B A (2*A.card) B.card
  rw [visits_disjoint hdis.symm] at zc
  have zc' := zc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (B.card^2)
    (Nat.add_le_add_left limited _)) _)
  have hh := scalar (bn.trans_le hs) hs ih zc'
  rw [lists_union_targets d _ _ _ sep,lists_union_pins d hdis,
    Finset.card_union_of_disjoint hdis]
  nlinarith only [hh,tar]

theorem two (S : Finset V) (hS : S.card = 2) :
    S.card^2 ≤ 2*lists d S S := by
  have h (p : V) (hp : p ∈ S) : ((S.erase p).image (d p)).card = 1 := by
    have e : (S.erase p).card = 1 := by rw [Finset.card_erase_of_mem hp,hS]
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp e
    simp [hx]
  simp only [lists, Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_one,hS]
  decide

theorem exists_pin (S : Finset V) (hs : 2 ≤ S.card)
    (ht : S.card ^ 2 ≤ 2 * lists d S S) :
    ∃ p ∈ S, (S.card + 1) / 2 ≤ ((S.erase p).image (d p)).card := by
  by_contra! hn
  have hp (p : V) (h : p ∈ S) : 2*((S.erase p).image (d p)).card ≤ S.card - 1 := by
    have := hn p h
    omega
  have hh := Finset.sum_le_sum hp
  simp only [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hh
  change 2 * lists d S S ≤ S.card * (S.card - 1) at hh
  have he : S.card-1+1 = S.card := by omega
  have hz := congrArg (fun n : ℕ => S.card*n) he
  nlinarith

end RationalShells
