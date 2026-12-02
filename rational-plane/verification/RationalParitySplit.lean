import Mathlib.Tactic

/-! A Gaussian parity split of any finite nonsingleton rational planar sample. -/

namespace RationalParitySplit

def d2 (p x : ℚ × ℚ) : ℚ := (p.1 - x.1)^2 + (p.2 - x.2)^2

private def zi (p x : ℤ × ℤ) : ℤ := (p.1 - x.1)^2 + (p.2 - x.2)^2

private theorem sqParity (a : ℤ) : a ^ 2 % 2 = a % 2 := by
  rw [pow_two, Int.mul_emod]
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> decide

private theorem zi_mod (p x : ℤ × ℤ) :
    zi p x % 2 = ((p.1 + p.2) - (x.1 + x.2)) % 2 := by
  unfold zi
  rw [Int.add_emod, sqParity, sqParity, ← Int.add_emod]
  congr 1
  ring

private def Coloring {I : Type*} (f : I → ℤ × ℤ) : Prop :=
  ∃ c : I → Prop, (∃ i, c i) ∧ (∃ i, ¬ c i) ∧
    ∀ p x y, zi (f p) (f x) = zi (f p) (f y) → (c x ↔ c y)

private theorem integralColor {I : Type*} (a b : I) (m : ℕ) :
    ∀ f : I → ℤ × ℤ, (zi (f a) (f b)).toNat = m →
      0 < zi (f a) (f b) → Coloring f := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro f hm hp
    let s (i : I) := (f i).1 + (f i).2
    by_cases hall : ∀ i, s i % 2 = s a % 2
    · let t (i : I) := (f i).1 - (f i).2
      let g (i : I) : ℤ × ℤ := ((s i - s a) / 2, (t i - t a) / 2)
      have h₁ (i : I) : 2 * (g i).1 = s i - s a := by
        have := hall i
        dsimp [g]
        omega
      have h₂ (i : I) : 2 * (g i).2 = t i - t a := by
        have := hall i
        dsimp [g, s, t] at *
        omega
      have scale (p x : I) : 2 * zi (g p) (g x) = zi (f p) (f x) := by
        have hdouble : 4 * zi (g p) (g x) = 2 * zi (f p) (f x) := by
          calc
            4 * zi (g p) (g x) =
                (2*(g p).1 - 2*(g x).1)^2 + (2*(g p).2 - 2*(g x).2)^2 := by
                  unfold zi
                  ring
            _ = 2 * zi (f p) (f x) := by
                  rw [h₁, h₁, h₂, h₂]
                  dsimp [s, t, zi]
                  ring
        omega
      have hab := scale a b
      have hlt : (zi (g a) (g b)).toNat < m := by omega
      obtain ⟨c, hc, hd, he⟩ := ih _ hlt g rfl (by omega)
      refine ⟨c, hc, hd, fun p x y hxy => he p x y ?_⟩
      have := scale p x
      have := scale p y
      omega
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      refine ⟨fun i => s i % 2 = s a % 2, ⟨a, rfl⟩, ⟨i, hi⟩, ?_⟩
      intro p x y hxy
      have hh := congrArg (fun z : ℤ => z % 2) hxy
      change zi (f p) (f x) % 2 = zi (f p) (f y) % 2 at hh
      rw [zi_mod, zi_mod] at hh
      change (s p - s x) % 2 = (s p - s y) % 2 at hh
      omega

private theorem clearCoordinates (T : Finset ℚ) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ x ∈ T, ∃ a : ℤ, (a : ℚ) = m * x := by
  classical
  let m := ∏ x ∈ T, x.den
  refine ⟨m, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr (fun x _ => x.den_ne_zero)
  · intro x hx
    have hd : x.den ∣ m := Finset.dvd_prod_of_mem _ hx
    obtain ⟨k, hk⟩ := hd
    refine ⟨x.num * k, ?_⟩
    rw [hk]
    push_cast
    have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have hxden : x * (x.den : ℚ) = x.num := (eq_div_iff hden).mp x.num_div_den.symm
    rw [← hxden]
    ring

theorem exists_split (S : Finset (ℚ × ℚ)) (hS : 1 < S.card) :
    ∃ A B : Finset (ℚ × ℚ), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      A ∪ B = S ∧ ∀ p ∈ S, ∀ x ∈ A, ∀ y ∈ B, d2 p x ≠ d2 p y := by
  classical
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp hS
  let T := S.image Prod.fst ∪ S.image Prod.snd
  obtain ⟨m,hm,hclear⟩ := clearCoordinates T
  have hx (i : ↥S) : ∃ z : ℤ, (z : ℚ) = (m : ℚ) * i.val.1 :=
    hclear _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.property))
  have hy (i : ↥S) : ∃ z : ℤ, (z : ℚ) = (m : ℚ) * i.val.2 :=
    hclear _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.property))
  let f (i : ↥S) : ℤ × ℤ := ((hx i).choose, (hy i).choose)
  have sc (p x : ↥S) : (zi (f p) (f x) : ℚ) =
      (m : ℚ)^2 * d2 p.val x.val := by
    unfold zi d2
    push_cast
    dsimp only [f]
    rw [(hx p).choose_spec, (hx x).choose_spec, (hy p).choose_spec, (hy x).choose_spec]
    ring
  have hpos : 0 < d2 a b := by
    unfold d2
    by_cases h₁ : a.1 = b.1
    · have h₂ : a.2 - b.2 ≠ 0 := fun h => hab (Prod.ext h₁ (sub_eq_zero.mp h))
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₂)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h₁)) (sq_nonneg _)
  let a' : ↥S := ⟨a,ha⟩
  let b' : ↥S := ⟨b,hb⟩
  have hi : 0 < zi (f a') (f b') := by
    have hq : 0 < (zi (f a') (f b') : ℚ) := by
      rw [sc]
      exact mul_pos (by positivity) hpos
    exact_mod_cast hq
  obtain ⟨c,hc,hd,he⟩ := integralColor a' b' _ f rfl hi
  let C (x : ℚ × ℚ) : Prop := ∃ hx : x ∈ S, c ⟨x,hx⟩
  refine ⟨S.filter C, S.filter (fun x => ¬C x), ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := hc
    exact ⟨i.val, Finset.mem_filter.mpr ⟨i.property,i.property,hi⟩⟩
  · obtain ⟨i,hi⟩ := hd
    exact ⟨i.val, Finset.mem_filter.mpr ⟨i.property,fun ⟨_,h⟩ => hi h⟩⟩
  · exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
  · ext i
    simp [or_iff_not_imp_left]
    tauto
  · intro p hp x hx' y hy' hxy
    obtain ⟨hx', ⟨_,hcx⟩⟩ := Finset.mem_filter.mp hx'
    obtain ⟨hy', hcy⟩ := Finset.mem_filter.mp hy'
    apply hcy
    refine ⟨hy', (he ⟨p,hp⟩ ⟨x,hx'⟩ ⟨y,hy'⟩ ?_).mp hcx⟩
    have hq : (zi (f ⟨p,hp⟩) (f ⟨x,hx'⟩) : ℚ) =
              (zi (f ⟨p,hp⟩) (f ⟨y,hy'⟩) : ℚ) := by
      rw [sc, sc]
      exact congrArg ((m : ℚ)^2 * ·) hxy
    exact_mod_cast hq

#print axioms exists_split
end RationalParitySplit
