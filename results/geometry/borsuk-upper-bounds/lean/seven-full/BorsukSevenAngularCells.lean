import BorsukSevenAngularViews
open scoped BigOperators
namespace OSP.Borsuk

def SevenTailY (j : Fin 6) (b : Bool) (x : Fin 6 → ℝ) : Prop :=
  ∃ V : SevenYView x, V.j=j ∧ V.b=b ∧ V.A≤117/100

def SevenFirstY (x : Fin 6 → ℝ) : Prop := ∃ V : SevenYView x, 117/100≤V.A

theorem seven_Rnorm_unit {x : Fin 6 → ℝ} (ex : energy x=1) :
    Real.sqrt (energy x)=1 := by rw [ex,Real.sqrt_one]

theorem seven_X_Y_tail {x y : Fin 6 → ℝ} {j : Fin 6} {b : Bool}
    (ex : energy x=1) (ey : energy y=1) (hx : SevenXAxis j b x) (hy : SevenTailY j b y) :
    -(17/200:ℝ) ≤ coordinatesDot x y := by
  obtain ⟨V,rfl,rfl,_⟩ := hy
  have h := seven_xaxis_moved_tail_pair ex hx V.first V.axis V.profile V.tail_sq
  rw [V.energy_norm ey,V.scale] at h
  have h' := dot_scaling_six (a:=1) (b:=V.t) x y
  simp only [one_mul] at h'
  rw [h'] at h
  apply le_of_mul_le_mul_left (a:=V.t) _ V.tpos
  linarith only [h]

theorem seven_tail_Y_Y {x y : Fin 6 → ℝ} {j : Fin 6} {b : Bool}
    (ex : energy x=1) (ey : energy y=1) (hx : SevenTailY j b x) (hy : SevenTailY j b y) :
    -(17/200:ℝ) ≤ coordinatesDot x y := by
  obtain ⟨V,hVj,hVb,_⟩ := hx
  obtain ⟨W,hWj,hWb,_⟩ := hy
  have hj : V.j=W.j := hVj.trans hWj.symm
  have hb : V.b=W.b := hVb.trans hWb.symm
  have h := seven_same_moved_tail_pair (b:=V.b) V.j0 V.first W.first V.axis
    (by rw [hj,hb]; exact W.axis) V.profile W.profile (fun i _ => V.lo i) (fun i _ => W.lo i) V.sum
    (by rw [hj]; exact W.sum)
  rw [V.scale,W.scale,dot_scaling_six] at h
  have hh := pos_of_mul_pos_right h (mul_pos V.tpos W.tpos).le
  linarith only [hh]

theorem seven_first_Y_Y {x y : Fin 6 → ℝ}
    (hx : SevenFirstY x) (hy : SevenFirstY y) : -(17/200:ℝ) ≤ coordinatesDot x y := by
  obtain ⟨V,hA⟩ := hx
  obtain ⟨W,hA'⟩ := hy
  have hVj : V.j∈tails 0 := by simp [tails,V.j0]
  have hWj : W.j∈tails 0 := by simp [tails,W.j0]
  have hVs : |V.y V.j|=1 := by
    rw [abs_of_signed_nonneg (wordSign_sq V.b) (by rw [V.axis_signed]; norm_num),V.axis_signed]
  have hWs : |W.y W.j|=1 := by
    rw [abs_of_signed_nonneg (wordSign_sq W.b) (by rw [W.axis_signed]; norm_num),W.axis_signed]
  have h := seven_first_moved_pair hVj hWj hVs hWs V.first W.first hA hA' V.profile W.profile
    (fun k hk => ⟨V.lo k,V.hi k (Finset.mem_erase.mp hk).1⟩)
    (fun k hk => ⟨W.lo k,W.hi k (Finset.mem_erase.mp hk).1⟩)
    V.first_sum W.first_sum V.parity W.parity
  rw [V.scale,W.scale,dot_scaling_six] at h
  have hh := pos_of_mul_pos_right h (mul_pos V.tpos W.tpos).le
  linarith only [hh]

theorem seven_old_Y_tail {x y : Fin 6 → ℝ} {j : Fin 6} {b : Bool}
    (ex : energy x=1) (ey : energy y=1) (hx : x∈sixAxisSet j b) (hy : SevenTailY j b y) :
    -(17/200:ℝ) ≤ coordinatesDot x y := by
  obtain ⟨V,rfl,rfl,hA⟩ := hy
  have hm (k : Fin 6) (hk : k∈others 0 V.j) : |V.y k|≤1 := V.hi k (mem_others.mp hk).2
  have h : -(17/200)*Real.sqrt (energy x)*Real.sqrt (energy V.y) ≤ coordinatesDot x V.y := by
    rcases hx with h|h
    · exact seven_original_Q_moved_tail_pair V.j0 (wordSign_sq V.b) h V.first V.axis_signed hA V.profile hm V.sum
    · obtain ⟨a,h,hp⟩ := six_shift_witness h
      exact seven_old_P_moved_tail_pair V.j0 (wordSign_sq V.b) h V.first V.axis_signed hA V.profile
        hp V.parity (fun i _ => V.lo i) hm V.sum
  rw [seven_Rnorm_unit ex,V.energy_norm ey,V.scale,mul_one] at h
  have h' := dot_scaling_six (a:=1) (b:=V.t) x y
  simp only [one_mul] at h'
  rw [h'] at h
  apply le_of_mul_le_mul_left (a:=V.t) _ V.tpos
  linarith only [h]

theorem seven_old_Y_first {x y : Fin 6 → ℝ}
    (hx : x∈sixAxisSet 0 true) (hy : SevenFirstY y) :
    -(17/200:ℝ) ≤ coordinatesDot x y := by
  obtain ⟨V,hA⟩ := hy
  have hm (k : Fin 6) (hk : k∈tails 0) : |V.y k|≤1 := V.hi k (Finset.mem_erase.mp hk).1
  have h : 0≤coordinatesDot x V.y := by
    rcases hx with h|h
    · exact seven_old_Q_moved_first_pair h V.first hA V.profile hm V.first_sum
    · obtain ⟨a,h,hp⟩ := six_shift_witness h
      apply seven_old_P_moved_first_pair (a:=a) _ V.first hA V.profile hp V.parity
        (fun i _ => V.lo i) hm V.first_sum
      simpa [wordSign] using h
  rw [V.scale] at h
  have h' := dot_scaling_six (a:=1) (b:=V.t) x y
  simp only [one_mul] at h'
  rw [h'] at h
  have hh := nonneg_of_mul_nonneg_right h V.tpos
  linarith only [hh]

theorem seven_old_X {x y : Fin 6 → ℝ} {j : Fin 6} {b : Bool}
    (ex : energy x=1) (ey : energy y=1) (hx : x∈sixAxisSet j b) (hy : SevenXAxisReal j b y) :
    -(17/200:ℝ) ≤ coordinatesDot x y := by
  rcases hx with h|h
  · have h' := seven_old_Q_xaxis_pair ey hy.1 h
    linarith only [h']
  · obtain ⟨a,h,hp⟩ := six_shift_witness h
    have h' := seven_old_P_xaxis_pair ey hy.1 h hp hy.2.1 hy.2.2
    simpa only [seven_Rnorm_unit ex,mul_one] using h'

#print axioms seven_X_Y_tail
#print axioms seven_tail_Y_Y
#print axioms seven_first_Y_Y
#print axioms seven_old_Y_tail
#print axioms seven_old_Y_first
#print axioms seven_old_X
end OSP.Borsuk
