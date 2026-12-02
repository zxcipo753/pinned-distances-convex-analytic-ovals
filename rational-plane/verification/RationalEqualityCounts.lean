import RationalPinnedDistances

/-! Equality in the finite counting argument for rational pinned distances. -/
namespace RationalEqualityCounts
open Finset RationalShells RationalBisector

/-- Both scalar inequalities in the induction step are strict away from
a balanced split with an extremal larger part. -/
private theorem tight_values {a b u m : ℕ} (hb : 0 < b) (hab : b ≤ a)
    (hu : a^2 ≤ 2*u) (hend : 2*(u+m) ≤ a^2+b^2)
    (hv : 2*(2*a)*b*(b*a) ≤ (2*a)^2*m + b^2*(b*a+2*u)) :
    a=b ∧ 2*u=a^2 := by
  zify at hb hab hu hend hv ⊢
  have ha : 0 < (a:ℤ) := by omega
  have coef : 0 < 2*(a:ℤ)^2-(b:ℤ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ (a:ℤ)+b by omega),
      mul_self_pos.mpr (ne_of_gt ha)]
  have sum : (2*(a:ℤ)^2-(b:ℤ)^2)*(2*(u:ℤ)-(a:ℤ)^2) +
      (a:ℤ)*(b:ℤ)^2*((a:ℤ)-b) ≤ 0 := by
    nlinarith only [hv, mul_nonneg (show 0 ≤ (2:ℤ)*a^2 by positivity) (sub_nonneg.mpr hend)]
  have first := mul_nonneg coef.le (sub_nonneg.mpr hu)
  have c : 0 < (a:ℤ)*(b:ℤ)^2 := by positivity
  have second := mul_nonneg c.le (sub_nonneg.mpr hab)
  constructor
  · by_contra! h
    have := mul_pos c (show 0 < (a:ℤ)-b by omega)
    linarith
  · by_contra! h
    have := mul_pos coef (show 0 < 2*(u:ℤ)-(a:ℤ)^2 by omega)
    linarith

private theorem tight_side {A B : Finset Point} (hd : Disjoint A B)
    (hs : 2 ≤ A.card) (hb : B.Nonempty) (hab : B.card ≤ A.card)
    (hp : NoThreeCollinear (A ∪ B))
    (sep : ∀ p ∈ A ∪ B, ∀ x ∈ A, ∀ y ∈ B, squaredDistance p x ≠ squaredDistance p y)
    (he : 2*lists squaredDistance (A ∪ B) (A ∪ B) = (A ∪ B).card^2) :
    A.card=B.card ∧ 2*lists squaredDistance A A=A.card^2 ∧
      2*lists squaredDistance B A=A.card^2 ∧
      ties squaredDistance B A=A.card^2 ∧
      ties squaredDistance (A ∪ B) A=2*(A.card*(A.card-1)) := by
  let d := squaredDistance
  have aa := cap d (X := A ∪ B) (Y := A) (fun _ _ _ _ h => bisector_card_le_two hp h)
  have bb := cap d (X := A ∪ B) (Y := B) (fun _ _ _ _ h => bisector_card_le_two hp h)
  have za := twice_loss d A A
  rw [visits_same] at za
  have capA := aa
  rw [ties_union_pins d hd] at aa
  have limited : ties d B A ≤ 2*lists d A A := by omega
  have zb := twice_loss d (A ∪ B) B
  rw [visits_targets Finset.subset_union_right, Finset.card_union_of_disjoint hd] at zb
  have bn := Finset.card_pos.mpr hb
  have tar : A.card*B.card ≤ lists d (A ∪ B) B := by
    have e : A.card+B.card-1 = A.card+(B.card-1) := by omega
    rw [e,Nat.mul_add] at zb
    rw [Nat.mul_comm A.card]
    omega
  have wm := weighted_moment d B A (2*A.card) B.card
  rw [visits_disjoint hd.symm] at wm
  have wlim := wm.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (B.card^2)
    (Nat.add_le_add_left limited _)) _)
  change 2*lists d (A ∪ B) (A ∪ B) = (A ∪ B).card^2 at he
  rw [lists_union_targets d _ _ _ sep,lists_union_pins d hd,
    Finset.card_union_of_disjoint hd] at he
  have small : 2*(lists d A A + lists d B A) ≤ A.card^2+B.card^2 := by
    nlinarith only [he,tar]
  have ih := RationalHalf.sum_squared_distance_counts
    (noThreeCollinear_mono hp Finset.subset_union_left) hs
  change A.card^2 ≤ 2*lists d A A at ih
  have ⟨bal, tight⟩ := tight_values bn hab ih small wlim
  have pair : 2*lists d B A = A.card^2 := by
    rw [← bal] at wlim small
    zify at wlim small tight ⊢
    by_contra! bad
    have low : 2*(lists d B A:ℤ)<(A.card:ℤ)^2 := by omega
    nlinarith only [wlim,
      mul_pos (show 0 < (2:ℤ)*A.card^2 by positivity) (sub_pos.mpr low),
      congrArg (fun z:ℤ => (A.card:ℤ)^2*z) tight]
  have maxed : ties d B A = 2*lists d A A := by
    rw [← bal] at wm
    zify at wm limited tight pair ⊢
    by_contra! bad
    have low : (ties d B A:ℤ)<(A.card:ℤ)^2 := by omega
    nlinarith only [wm, mul_pos (show 0 < (A.card:ℤ)^2 by positivity) (sub_pos.mpr low),
      congrArg (fun z:ℤ => (2:ℤ)*A.card^2*z) pair]
  refine ⟨bal,tight,pair,maxed.trans tight,?_⟩
  rw [ties_union_pins d hd]
  omega

open PinnedDistances

private theorem bisectors_of_cap {P A : Finset Point} (hp : NoThreeCollinear P)
    (h : ties squaredDistance P A = 2*(A.card*(A.card-1))) :
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (P.filter fun p => squaredDistance p x = squaredDistance p y).card=2 := by
  let d := squaredDistance
  let count := fun xy : Point × Point => (P.filter fun p => d p xy.1 = d p xy.2).card
  have upper (xy) (hxy : xy ∈ A.offDiag) : count xy ≤ 2 :=
    bisector_card_le_two hp (Finset.mem_offDiag.mp hxy).2.2
  have row (p : Point) :
      (orderedCollisions (A.erase p) (d p)).card ≤
        ∑ xy ∈ A.offDiag, if d p xy.1 = d p xy.2 then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    apply Finset.card_le_card
    intro xy hxy
    simp only [orderedCollisions, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_erase] at hxy ⊢
    tauto
  have lower : ties d P A ≤ ∑ xy ∈ A.offDiag, count xy := by
    have z := Finset.sum_le_sum (s := P) (fun p _ => row p)
    rw [Finset.sum_comm] at z
    simpa [count, ties, ← Finset.sum_filter] using z
  have eqn : ∑ xy ∈ A.offDiag, count xy = ∑ _ ∈ A.offDiag, (2:ℕ) := by
    apply le_antisymm (Finset.sum_le_sum upper)
    change ties d P A = _ at h
    rw [h] at lower
    simpa [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_comm] using lower
  exact fun x hx y hy hxy => (Finset.sum_eq_sum_iff_of_le upper).mp eqn (x,y)
    (Finset.mem_offDiag.mpr ⟨hx,hy,hxy⟩)

private theorem double_shells {X Y : Finset Point} (hd : Disjoint X Y)
    (hm : 2 * lists squaredDistance X Y = visits X Y)
    (ht : ties squaredDistance X Y = visits X Y) :
    ∀ p ∈ X, ∀ q ∈ Y.image (squaredDistance p),
      (Y.filter fun x => squaredDistance p x = q).card=2 := by
  let d := squaredDistance
  let rowL := fun p : Point => 4*(Y.erase p).card
  let rowR := fun p : Point => 4*((Y.erase p).image (d p)).card +
    ((Y.erase p).card + (orderedCollisions (Y.erase p) (d p)).card)
  have leRow (p) (_ : p ∈ X) : rowL p ≤ rowR p := by
    simpa [rowL,rowR,visits,lists,ties] using weighted_moment d {p} Y 2 1
  have sums : ∑ p ∈ X, rowL p = ∑ p ∈ X, rowR p := by
    simp only [rowL,rowR,Finset.sum_add_distrib,← Finset.mul_sum]
    change 4*visits X Y = 4*lists d X Y + (visits X Y+ties d X Y)
    change 2*lists d X Y = _ at hm
    change ties d X Y = _ at ht
    omega
  intro p hp q hq
  have eqRow := (Finset.sum_eq_sum_iff_of_le leRow).mp sums p hp
  have er : Y.erase p = Y := Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hd hp)
  simp only [rowL,rowR,er] at eqRow
  let k := fun r => (Y.filter fun x => d p x=r).card
  let pairs := fun r => ((Y.filter fun x => d p x=r).offDiag).card
  let labels := Y.image (d p)
  have mass : ∑ r ∈ labels, k r = Y.card := (Finset.card_eq_sum_card_image ..).symm
  have col : ∑ r ∈ labels, pairs r = (orderedCollisions Y (d p)).card :=
    (orderedCollisions_card ..).symm
  have sizes (r) : k r + pairs r = k r * k r := by
    simp only [pairs, Finset.offDiag_card]
    change k r + (k r*k r - k r) = _
    exact Nat.add_sub_of_le (Nat.le_mul_self _)
  have leGroup (r) (_ : r ∈ labels) : 4*k r ≤ 4+(k r+pairs r) := by
    rw [sizes]
    nlinarith [sq_nonneg ((k r : ℤ)-2)]
  have eqGroup : ∑ r ∈ labels, 4*k r = ∑ r ∈ labels, (4+(k r+pairs r)) := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,mass,col,Finset.sum_const,smul_eq_mul]
    simpa only [labels,Nat.mul_comm labels.card 4] using eqRow
  have eqn := (Finset.sum_eq_sum_iff_of_le leGroup).mp eqGroup q hq
  rw [sizes] at eqn
  change k q = 2
  nlinarith only [eqn, sq_nonneg ((k q:ℤ)-2)]

/-- At an extremal split above the two-point base, both parts are extremal.
All positive cross shells have two sites, and each same-part pair has two
witnesses on its perpendicular bisector in the parent. -/
theorem split_rigidity {A B : Finset Point} (hd : Disjoint A B) (ha : A.Nonempty)
    (hb : B.Nonempty) (hn : 3 ≤ (A ∪ B).card) (hp : NoThreeCollinear (A ∪ B))
    (sep : ∀ p ∈ A ∪ B, ∀ x ∈ A, ∀ y ∈ B, squaredDistance p x ≠ squaredDistance p y)
    (he : 2*lists squaredDistance (A ∪ B) (A ∪ B) = (A ∪ B).card^2) :
    A.card = B.card ∧ 2*lists squaredDistance A A=A.card^2 ∧
    2*lists squaredDistance B B=B.card^2 ∧
    (∀ p ∈ B, ∀ q ∈ A.image (squaredDistance p),
      (A.filter fun x => squaredDistance p x=q).card=2) ∧
    (∀ p ∈ A, ∀ q ∈ B.image (squaredDistance p),
      (B.filter fun x => squaredDistance p x=q).card=2) ∧
    (∀ x ∈ A, ∀ y ∈ A, x≠y → ((A∪B).filter fun p => squaredDistance p x=squaredDistance p y).card=2) ∧
    (∀ x ∈ B, ∀ y ∈ B, x≠y → ((A∪B).filter fun p => squaredDistance p x=squaredDistance p y).card=2) := by
  have hr := Finset.card_union_of_disjoint hd
  have hpr : NoThreeCollinear (B ∪ A) := Finset.union_comm A B ▸ hp
  have her : 2*lists squaredDistance (B ∪ A) (B ∪ A)=(B ∪ A).card^2 := Finset.union_comm A B ▸ he
  have sepr : ∀ p ∈ B ∪ A, ∀ x ∈ B, ∀ y ∈ A, squaredDistance p x ≠ squaredDistance p y := by
    intro p h x hx y hy
    exact (sep _ (Finset.union_comm B A ▸ h) _ hy _ hx).symm
  have bal : A.card = B.card := by
    by_cases hab : B.card ≤ A.card
    · exact (tight_side hd (by omega) hb hab hp sep he).1
    · exact (tight_side hd.symm (by omega) ha (by omega) hpr sepr her).1.symm
  obtain ⟨_,a,ac,atc,atot⟩ := tight_side hd (by omega) hb bal.ge hp sep he
  obtain ⟨_,b,bc,btc,btot⟩ := tight_side hd.symm (by omega) ha bal.le hpr sepr her
  rw [Finset.union_comm B A] at btot
  have mBA : visits B A = A.card^2 := by rw [visits_disjoint hd.symm,← bal,pow_two]
  have mAB : visits A B = B.card^2 := by rw [visits_disjoint hd,bal,pow_two]
  exact ⟨bal,a,b,double_shells hd.symm (ac.trans mBA.symm) (atc.trans mBA.symm),
    double_shells hd (bc.trans mAB.symm) (btc.trans mAB.symm),
    bisectors_of_cap hp atot,bisectors_of_cap hp btot⟩

#print axioms split_rigidity
end RationalEqualityCounts
