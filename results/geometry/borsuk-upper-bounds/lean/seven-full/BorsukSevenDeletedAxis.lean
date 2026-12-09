import BorsukSevenPlus
open scoped BigOperators
namespace OSP.Borsuk

def plusFrameSix (e : EvenWord 6) := signedFrame (fun i => wordSign (e.1 i))

def PlusMoved (x : Fin 6 → ℝ) : Prop :=
  (∀ i, |x i| ≤ x 0) ∧
  ((∀ i, 0 ≤ x i) ∨
    ∃ (i : Fin 6) (a : ℝ), i ≠ 0 ∧ 0 ≤ a ∧ x i = -a ∧ ∀ k, k ≠ i → a ≤ x k)

theorem deleted_axis_dominates {x : Fin 6 → ℝ} (hx : x ∈ sixAxisSet 0 false) :
    ∀ i, |x i| ≤ x 0 := by
  rcases hx with hx|hx
  · have h : SixAxisOriginal 0 (wordSign false) x := hx
    simpa [wordSign] using h.2.1
  · obtain ⟨a,h,_⟩ := six_shift_witness hx
    have h' : SixShiftAxes 0 (x 0) a x := by simpa [wordSign] using h
    have h0 : 0 ≤ x 0 := by linarith only [h'.1,shift_axis_nonneg h']
    intro i
    by_cases hi:i=0
    · simpa [hi,abs_of_nonneg h0]
    · exact shift_axis_max h' i (by simp [tails,hi])

theorem deleted_axis_reassignment {x : Fin 6 → ℝ} (hx : x ∈ sixAxisSet 0 false) :
    ∃ e : EvenWord 6, e.1 0=false ∧ PlusMoved (plusFrameSix e x) := by
  classical
  have hd := deleted_axis_dominates hx
  have hm : 0 ≤ x 0 := (abs_nonneg _).trans (hd 0)
  have hs0 : coordSign x 0 = 1 := if_neg (not_lt.mpr hm)
  rcases coordSign_cases x with hp|hn
  · obtain ⟨e,he⟩ := signedWord (coordSign_sq x) hp
    have hE (k : Fin 6) : plusFrameSix e x k=|x k| := by
      change wordSign (e.1 k)*x k=|x k|
      rw [congrFun he k,coordSign_abs]
    refine ⟨e, wordSign_injective (by simpa [hs0,wordSign] using congrFun he 0),
      (fun k => ?_), Or.inl (fun k => (hE k).symm ▸ abs_nonneg (x k))⟩
    rw [hE,hE,abs_abs,abs_of_nonneg hm]
    exact hd k
  · have hne : (tails (0:Fin 6)).Nonempty := Finset.card_pos.mp (by rw [tails_card]; decide)
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (tails (0:Fin 6)) (fun k => |x k|) hne
    have hi0 : i≠0 := (Finset.mem_erase.mp hi).1
    let f := flipAt (coordSign x) i
    have hp : (∏ k,f k)=1 := by dsimp [f]; rw [prod_flip,hn,neg_neg]
    have hF (k : Fin 6) : (f k)^2=1 := by
      by_cases hk:k=i <;> simp [f,flipAt,hk,coordSign_sq]
    obtain ⟨e,he⟩ := signedWord hF hp
    have hE (k : Fin 6) : plusFrameSix e x k=if k=i then -|x k| else |x k| := by
      change wordSign (e.1 k)*x k = _
      rw [congrFun he k]
      by_cases hk:k=i <;> simp [f,flipAt,hk,coordSign_abs,neg_mul]
    have h0 : plusFrameSix e x 0 = x 0 := by rw [hE,if_neg (Ne.symm hi0),abs_of_nonneg hm]
    refine ⟨e,wordSign_injective ?_,(fun k => ?_),
      Or.inr ⟨i,|x i|,hi0,abs_nonneg _,by simp [hE],?_⟩⟩
    · rw [congrFun he 0]
      simp [f,flipAt,Ne.symm hi0,hs0,wordSign]
    · rw [h0,hE]
      by_cases h:k=i <;> simp [h,hd]
    · intro k hk
      rw [hE,if_neg hk]
      by_cases h:k=0
      · rw [h,abs_of_nonneg hm]
        exact hd i
      · exact hmin k (by simp [tails,h])

theorem plus_moved_retained_pair {e : EvenWord 6} {x y : Fin 6 → ℝ}
    (ex : energy x=1) (hx : PlusMoved (plusFrameSix e x))
    (hy : RetainedCorner (plusFrameSix e y)) (hy0 : -(17/200:ℝ) ≤ plusFrameSix e y 0) :
    -(17/200:ℝ) ≤ coordinatesDot x y := by
  have hxunit : energy (plusFrameSix e x)=1 := by
    simpa [plusFrameSix,signedFrame,energy,mul_pow,wordSign_sq] using ex
  have hdot := signedFrame_dot (x:=x) (y:=y) (fun i => wordSign_sq (e.1 i))
  change coordinatesDot (plusFrameSix e x) (plusFrameSix e y)=coordinatesDot x y at hdot
  rw [← hdot]
  rcases hx with ⟨hD,hN|⟨i,a,hi,ha,hi',hP⟩⟩
  · exact unit_axis_dom_nonneg_new hxunit hN hD hy.1 hy0
  · exact plus_unit_moved_neg hxunit hi ha hi' hP hD hy hy0

#print axioms deleted_axis_reassignment
#print axioms plus_moved_retained_pair
end OSP.Borsuk
