import BorsukSevenYReassign
open scoped BigOperators
namespace OSP.Borsuk

structure SevenYView (x : Fin 6 → ℝ) where
  y : Fin 6 → ℝ
  j : Fin 6
  b : Bool
  t : ℝ
  A : ℝ
  T : ℝ
  g : ℝ
  j0 : j≠0
  tpos : 0<t
  scale : y=(fun k => t*x k)
  first : y 0= -A
  axis : y j=wordSign b
  profile : SevenYData A T g (Real.sqrt (energy y))
  hi : ∀ k,k≠0 → |y k|≤1
  lo : ∀ k,g≤|y k|
  sum : (∑ k∈others 0 j,|y k|)=T+3*g
  parity : 0<g → (∏ k,coordSign y k) = -1

theorem seven_signed_energy {e x : Fin 6 → ℝ} (he : ∀ i,(e i)^2=1) :
    energy (signedFrame e x)=energy x := by simp [energy,signedFrame,mul_pow,he]

theorem seven_signed_coordinate_involution {e x : Fin 6 → ℝ} (he : ∀ i,(e i)^2=1)
    (k : Fin 6) : x k=e k*signedFrame e x k := by
  unfold signedFrame
  rw [← mul_assoc,← pow_two,he,one_mul]

theorem seven_scale_sqrt {x : Fin 6 → ℝ} {t : ℝ} (ht : 0<t) :
    Real.sqrt (energy (fun k => t*x k))=t*Real.sqrt (energy x) := by
  rw [energy_scaling_six,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le]

theorem seven_minus_physical_views {x : Fin 6 → ℝ} {e : EvenWord 6}
    (he0 : e.1 0=true) (ex : energy x=1)
    (hx : RetainedCorner (plusFrameSix e x)) :
    (∃ t : ℝ, 0<t ∧ SevenMinusKeep (fun k => t*plusFrameSix e x k)) ∨ Nonempty (SevenYView x) := by
  let E (k : Fin 6) := wordSign (e.1 k)
  let z := plusFrameSix e x
  change RetainedCorner z at hx
  by_cases hz : z 0 < 0
  · exact Or.inl ⟨1,zero_lt_one,by simpa only [one_mul] using (show SevenMinusKeep z from ⟨hx,Or.inl hz⟩)⟩
  · have hZ : energy z=1 := (seven_signed_energy (fun k => wordSign_sq (e.1 k))).trans ex
    obtain ⟨j,t,hj,ht,h1,hmax,hv|⟨T,g,hP,hsum,hlo,hneg⟩⟩ :=
      seven_y_contact_normalize hx (le_of_not_gt hz) (by rw [hZ]; norm_num)
    · exact Or.inl ⟨t,ht,hv⟩
    let y (k : Fin 6) := t*x k
    let w (k : Fin 6) := t*z k
    let A := w 0
    have hW : w=signedFrame E y := by
      funext k
      dsimp [w,y,z,E,plusFrameSix,signedFrame]
      ring
    have hInv (k : Fin 6) : y k=E k*w k := by
      rw [hW]
      exact seven_signed_coordinate_involution (fun i => wordSign_sq (e.1 i)) k
    have hAbs (k : Fin 6) : |w k|=|y k| := by
      rw [hW]
      exact signed_abs_eq (fun i => wordSign_sq (e.1 i)) k
    have hN : energy w=energy y := by rw [hW]; exact seven_signed_energy (fun i => wordSign_sq (e.1 i))
    have hY0 : y 0= -A := by rw [hInv 0]; simp [E,he0,wordSign,A]
    have hYj : y j=wordSign (e.1 j) := by rw [hInv j,show w j=1 from h1,mul_one]
    have hp : SevenYData A T g (Real.sqrt (energy y)) := by
      rw [← hN]; exact hP
    have hh (k : Fin 6) : g≤|y k| := by
      by_cases hk:k=j
      · subst k
        rw [← hAbs j,show w j=1 from h1,abs_one]
        have hbr := seven_moved_brackets hp
        rcases hbr with ⟨_,hg⟩|⟨_,hg⟩ <;> linarith only [hg]
      · rw [← hAbs k]
        exact hlo k (by simp [tails,hk])
    have hpar : 0<g → (∏ k,coordSign y k) = -1 := by
      intro hg
      obtain ⟨l,hl⟩ := hneg hg
      have hR := seven_retained_scale ht hx
      change RetainedCorner w at hR
      change w l<0 at hl
      rw [hW] at hR hl
      exact corner_transfer_parity (fun i => wordSign_sq (e.1 i)) e.2 hR.1 hl
    refine Or.inr ⟨⟨y,j,e.1 j,t,A,T,g,hj,ht,rfl,hY0,hYj,hp,?_,hh,?_,hpar⟩⟩
    · intro k hk; rw [← hAbs k]; exact hmax k hk
    · refine Eq.trans (Finset.sum_congr rfl (fun k _ => (hAbs k).symm)) hsum

theorem seven_dot_unscale {x y : Fin 6 → ℝ} {t u : ℝ}
    (ht : 0<t) (hu : 0<u) (hx : energy x=1) (hy : energy y=1)
    (hh : -(17/200)*Real.sqrt (energy (fun k => t*x k))*Real.sqrt (energy (fun k => u*y k)) ≤
      coordinatesDot (fun k => t*x k) (fun k => u*y k)) :
    -(17/200:ℝ) ≤ coordinatesDot x y := by
  rw [seven_scale_sqrt ht,seven_scale_sqrt hu,hx,hy,Real.sqrt_one,mul_one,mul_one,dot_scaling_six] at hh
  apply le_of_mul_le_mul_left (a:=t*u) _ (mul_pos ht hu)
  linarith only [hh]

def SevenXAxisReal (j : Fin 6) (b : Bool) (x : Fin 6 → ℝ) : Prop :=
  SevenXAxis j b x ∧ (∏ i,coordSign x i) = -1 ∧ ∀ i∈tails j,-x 0≤|x i|

theorem seven_plus_excess_real {x : Fin 6 → ℝ} {e : EvenWord 6}
    (he0 : e.1 0=false) (h : RetainedCorner (plusFrameSix e x))
    (h0 : plusFrameSix e x 0 ≤ -(17/200:ℝ)) :
    (∃ j b, SevenXAxisReal j b x) ∨ ∃ f : EvenWord 6, f.1 0=true ∧ SevenXCore (plusFrameSix f x) := by
  rcases seven_plus_excess_reassign he0 h h0 with ⟨j,b,hX⟩|hC
  · left
    let E (i : Fin 6) := wordSign (e.1 i)
    let z := plusFrameSix e x
    change RetainedCorner z at h
    change z 0 ≤ -(17/200:ℝ) at h0
    have hh : z 0 < 0 := lt_of_le_of_lt h0 (by norm_num)
    have hz : z 0=x 0 := by simp [z,plusFrameSix,signedFrame,he0,wordSign]
    refine ⟨j,b,hX,corner_transfer_parity (fun i => wordSign_sq (e.1 i)) e.2 h.1 hh,?_⟩
    intro k _
    by_cases hk:k=0
    · subst k; exact neg_le_abs _
    · have hl := h.1.1 k 0 hk
      have hp : -x 0≤z k := by linarith only [hl,hz]
      have hA : |z k|=|x k| := signed_abs_eq (fun i => wordSign_sq (e.1 i)) k
      exact hp.trans ((le_abs_self _).trans (le_of_eq hA))
  · exact Or.inr hC

theorem SevenYView.energy_norm {x : Fin 6 → ℝ} (V : SevenYView x) (hx : energy x=1) :
    Real.sqrt (energy V.y)=V.t := by rw [V.scale,seven_scale_sqrt V.tpos,hx,Real.sqrt_one,mul_one]

theorem SevenYView.axis_signed {x : Fin 6 → ℝ} (V : SevenYView x) : wordSign V.b*V.y V.j=1 := by
  rw [V.axis,← pow_two,wordSign_sq]

theorem SevenYView.first_sum {x : Fin 6 → ℝ} (V : SevenYView x) :
    (∑ i∈tails 0,|V.y i|)=1+V.T+3*V.g := by
  have hj : V.j∈tails 0 := by simp [tails,V.j0]
  have h := Finset.sum_erase_add (tails 0) (fun i => |V.y i|) hj
  change (∑ i∈others 0 V.j,|V.y i|)+|V.y V.j|=(∑ i∈tails 0,|V.y i|) at h
  rw [V.sum,abs_of_signed_nonneg (wordSign_sq V.b) (by rw [V.axis_signed]; norm_num),V.axis_signed] at h
  linarith only [h]

theorem SevenYView.tail_sq {x : Fin 6 → ℝ} (V : SevenYView x) :
    (∑ i∈others 0 V.j,(V.y i)^2)≤V.T^2+3*V.g^2 := by
  have h := seven_four_residual_range (others_card (Ne.symm V.j0)) V.profile.g0 (fun i _ => V.lo i) V.sum
  simpa only [sq_abs] using h.2.2

#print axioms seven_minus_physical_views
#print axioms seven_plus_excess_real
#print axioms SevenYView.tail_sq
end OSP.Borsuk
