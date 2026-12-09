import BorsukSevenUnitAngular
namespace OSP.Borsuk

def SevenPlusCell (e : EvenWord 6) (x : Fin 6 → ℝ) : Prop :=
  (RetainedCorner (plusFrameSix e x) ∧ -(17/200:ℝ) ≤ plusFrameSix e x 0) ∨
    (x ∈ sixAxisSet 0 false ∧ PlusMoved (plusFrameSix e x))

theorem seven_plus_cell_angular {e : EvenWord 6} {x y : Fin 6 → ℝ}
    (hxE : energy x=1) (hyE : energy y=1)
    (hx : SevenPlusCell e x) (hy : SevenPlusCell e y) :
    -(17/200:ℝ) ≤ coordinatesDot x y := by
  rcases hx with ⟨hx,h0⟩|⟨hx,hxm⟩ <;> rcases hy with ⟨hy,h1⟩|⟨hy,hym⟩
  · have h := retained_corner_acute hx hy
    change 0 ≤ coordinatesDot (signedFrame (fun i => wordSign (e.1 i)) x)
      (signedFrame (fun i => wordSign (e.1 i)) y) at h
    rw [signedFrame_dot (fun i => wordSign_sq (e.1 i))] at h
    linarith only [h]
  · rw [dot_comm_six_tool]
    exact plus_moved_retained_pair hyE hym hx h0
  · exact plus_moved_retained_pair hxE hxm hy h1
  · have ha := six_label_acute (Sum.inl (0,false)) hx hy
    linarith only [ha]

theorem seven_deleted_axis_is_reassigned {x : Fin 6 → ℝ} (hx : x ∈ sixAxisSet 0 false) :
    ∃ e : EvenWord 6, e.1 0=false ∧ SevenPlusCell e x := by
  obtain ⟨e,h,h'⟩ := deleted_axis_reassignment hx
  exact ⟨e,h,Or.inr ⟨hx,h'⟩⟩

#print axioms seven_plus_cell_angular
#print axioms seven_deleted_axis_is_reassigned
end OSP.Borsuk
