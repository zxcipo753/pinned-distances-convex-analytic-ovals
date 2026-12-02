import RationalBisector
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Between
import Mathlib.Tactic

namespace RationalEuclidean

open RationalBisector

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def embed (p : Point) : Plane := WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

theorem embed_injective : Function.Injective embed := by
  intro p q h
  have h₀ := congrArg (fun z : Plane => z (0 : Fin 2)) h
  have h₁ := congrArg (fun z : Plane => z (1 : Fin 2)) h
  apply Prod.ext
  · exact_mod_cast (show (p.1 : ℝ) = (q.1 : ℝ) from h₀)
  · exact_mod_cast (show (p.2 : ℝ) = (q.2 : ℝ) from h₁)

theorem dist_sq (p x : Point) :
    dist (embed p) (embed x) ^ 2 = (squaredDistance p x : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, embed, squaredDistance, Real.dist_eq, sq_abs]

/-- Equality of the cardinalities for any target set, in particular after erasing
the pin when counting distinct positive lengths. -/
theorem card_dist_image_eq (p : Point) (T : Finset Point) :
    (T.image (fun x => dist (embed p) (embed x))).card =
      (T.image (squaredDistance p)).card := by
  classical
  let D := T.image (fun x => dist (embed p) (embed x))
  have hs : Set.InjOn (fun t : ℝ => t^2) (D : Set ℝ) := by
    rintro u hu v hv huv
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hv
    nlinarith [dist_nonneg (x := embed p) (y := embed x),
      dist_nonneg (x := embed p) (y := embed y),
      sq_nonneg (dist (embed p) (embed x) - dist (embed p) (embed y))]
  have he : D.image (fun t : ℝ => t^2) =
      (T.image (squaredDistance p)).image (fun r : ℚ => (r : ℝ)) := by
    simp [D, Finset.image_image, Function.comp_def, dist_sq]
  calc
    _ = (D.image (fun t : ℝ => t^2)).card := (Finset.card_image_of_injOn hs).symm
    _ = _ := he ▸ Finset.card_image_of_injective _ Rat.cast_injective

private theorem ratio_of_det_zero {a b c : Point} (hab : a ≠ b)
    (hd : (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)=0) :
    ∃ t : ℚ, c.1 = t*(b.1-a.1)+a.1 ∧ c.2 = t*(b.2-a.2)+a.2 := by
  by_cases h : b.1-a.1 = 0
  · have h₂ : b.2-a.2 ≠ 0 := by
      intro hz
      exact hab (Prod.ext (sub_eq_zero.mp h).symm (sub_eq_zero.mp hz).symm)
    rw [h, zero_mul, zero_sub, neg_eq_zero] at hd
    obtain hc := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left h₂)
    refine ⟨(c.2-a.2)/(b.2-a.2), ?_, ?_⟩
    · simp [h, hc]
    · rw [div_mul_cancel₀ _ h₂]; ring
  · refine ⟨(c.1-a.1)/(b.1-a.1), ?_, ?_⟩
    · rw [div_mul_cancel₀ _ h]; ring
    · field_simp [h]
      nlinarith [hd]

private theorem collinear_of_det_zero {a b c : Point} (hab : a ≠ b)
    (hd : (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)=0) :
    Collinear ℝ ({embed a, embed b, embed c} : Set Plane) := by
  obtain ⟨t, ht₀, ht₁⟩ := ratio_of_det_zero hab hd
  refine (collinear_iff_exists_forall_eq_smul_vadd _).2
    ⟨embed a, embed b - embed a, ?_⟩
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨(t : ℝ), ?_⟩
    ext i
    fin_cases i
    · change (c.1 : ℝ) = (t : ℝ)*((b.1 : ℝ)-(a.1 : ℝ))+(a.1 : ℝ)
      exact_mod_cast ht₀
    · change (c.2 : ℝ) = (t : ℝ)*((b.2 : ℝ)-(a.2 : ℝ))+(a.2 : ℝ)
      exact_mod_cast ht₁

/-- Vertices which are extreme in their real Euclidean convex hull satisfy the
determinant hypothesis used in the bisector-counting theorem. -/
theorem noThreeCollinear_of_extreme {S : Finset Point}
    (hext : ∀ p ∈ S, embed p ∈ (convexHull ℝ (embed '' (S : Set Point))).extremePoints ℝ) :
    NoThreeCollinear S := by
  have hn {u v w : Point} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
      (huv : u ≠ v) (hwv : w ≠ v) (h : Wbtw ℝ (embed u) (embed v) (embed w)) : False := by
    have hum := (mem_extremePoints_iff_forall_segment.mp (hext u hu)).1
    have hwm := (mem_extremePoints_iff_forall_segment.mp (hext w hw)).1
    have hc := (mem_extremePoints_iff_forall_segment.mp (hext v hv)).2
      _ hum _ hwm h.mem_segment
    exact hc.elim (fun e => huv (embed_injective e)) (fun e => hwv (embed_injective e))
  intro a ha b hb c hc hab hac hbc hd
  rcases (collinear_of_det_zero hab hd).wbtw_or_wbtw_or_wbtw with h | h | h
  · exact hn ha hb hc hab hbc.symm h
  · exact hn hb hc ha hbc hac h
  · exact hn hc ha hb hac.symm hab.symm h

end RationalEuclidean
