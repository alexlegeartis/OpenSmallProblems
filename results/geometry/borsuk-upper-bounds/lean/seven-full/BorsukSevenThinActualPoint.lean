import BorsukSevenThinUnsafe
import BorsukSevenThinRotationExclude
import BorsukSevenRadialChart
open scoped RealInnerProductSpace BigOperators
open OSP.Borsuk.ThickCertificate (rowRLo rowRHi rowU rowT rowH boxes forBand bandOK verified_bands real_height_data box_height_bridges ThickBox)
namespace OSP.Borsuk.ThinCertificate
set_option maxHeartbeats 2000000

theorem thin_row_box (b : Fin 14) :
    ∃ q∈boxes, q.r=rowRLo b ∧ q.R=rowRHi b ∧ q.T=rowT b ∧ q.U=rowU b := by
  have h := List.all_eq_true.mp verified_bands b (List.mem_finRange b)
  simp only [bandOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true] at h
  obtain ⟨⟨hn,_⟩,hc⟩ := h
  cases he:(forBand b) with
  | nil => simp [he] at hn
  | cons x xs =>
    have hx : x∈forBand b := by rw [he]; simp
    have hh := of_decide_eq_true (List.all_eq_true.mp hc x hx)
    exact ⟨x,(List.mem_filter.mp hx).1,hh.1,hh.2.1,hh.2.2.2.1,hh.2.2.2.2.1⟩

noncomputable def thinAxis (p : Fin 7 → E7) (n : E7) (r R h : ℝ) : E7 :=
  (-h/r) • (R⁻¹ • p 0)+(R/r) • n

theorem thin_unsafe_actual_point (b : Fin 14)
    {r h R B : ℝ} (p : Fin 7 → E7) (n x : E7) (w : Fin 7 → ℝ)
    (hr : 0<r) (hrL : (rowRLo b:ℝ)≤r) (hrH : r≤rowRHi b)
    (hR : 0<R) (h0 : 0≤h) (hh : h≤rowH b) (hRs : R^2+h^2=r^2)
    (hB0 : 0≤B) (hB : B^2=r^2-(1/(2*r)-r)^2)
    (hn : ⟪n,n⟫=1) (hpN : ∀ a,⟪n,p a⟫=0)
    (hw : ∀ a,0<w a) (hW : ∑ a,w a=1) (hcent : ∑ a,w a • p a=0)
    (hmax : ∀ a,w a≤w 0) (hA : AffineIndependent ℝ p)
    (hp : ∀ a,‖p a‖^2=R^2) (hDist : ∀ a b,‖p a-p b‖^2≤1)
    (hball : ‖x‖≤r) (hcontact : ∀ a,‖x-(h • n+p a)‖^2≤1) :
    let e := r⁻¹ • (p 0+h • n)
    let α := ⟪e,x⟫
    let S := ‖radialHorizontal e x‖
    0≤α → α≤rowU b →
    99999/100000<‖x‖^2+r^2+2*α*(1/(2*r)-r)+2*(17/200)*B*S →
    0<S ∧ (rowT b:ℝ)≤α ∧
      (⟪thinAxis p n r R h,x⟫/S < -(rowJ b:ℝ) ∨ (rowC b:ℝ)<⟪thinAxis p n r R h,x⟫/S) := by
  dsimp only
  intro hα0 hαU hunsafe
  let e : E7 := r⁻¹ • (p 0+h • n)
  let α := ⟪e,x⟫
  let S := ‖radialHorizontal e x‖
  obtain ⟨he,hen,hpole,_⟩ := seven_thin_facet_pole (p 0) (p 0) n hr hR hRs hn (hp 0) (hp 0) (hpN 0)
  have heN : ‖e‖=1 := by
    have H : ⟪e,e⟫=1 := he
    rw [real_inner_self_eq_norm_sq] at H
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (H.trans (by norm_num))
  have hαS : S^2+α^2=‖x‖^2 := radial_horizontal_norm_sq heN
  have hS0n : 0≤S := norm_nonneg _
  have hSr := (radial_horizontal_contract heN x).trans hball
  have hlim := seven_thin_unsafe_radius b (r:=r) (A:=α) (L:=‖x‖^2) (S:=S) (B:=B)
    hrL hrH hα0 hS0n hB0 (by linarith only [hαS]) hB (by simpa only [mul_comm,mul_left_comm,mul_assoc] using hunsafe)
  have hαl : (rowT b:ℝ)≤α := by
    obtain ⟨q,hq,hql,hqr,hqT,hqU⟩ := thin_row_box b
    have hin := box_height_bridges hq heN (by simpa [hql] using hrL)
      (by simpa [hqr] using hrH) hball rfl hB hB0 hα0
    by_contra! hlt
    have hz := hin.1 (by simpa [hqT] using hlt.le)
    linarith only [hunsafe,hz]
  obtain ⟨a,f,_,hf,_,hef,heq,hfdef,hsplit⟩ := seven_thin_rotation e n hr hR hRs he hn hen
  have hae : a=R⁻¹ • p 0 := by
    have H : (R/r) • a=(R/r) • (R⁻¹ • p 0) := add_right_cancel (heq.symm.trans hpole)
    exact (smul_right_injective E7 (div_ne_zero hR.ne' hr.ne')) H
  have hfAxis : f=thinAxis p n r R h := by rw [hfdef,hae]; rfl
  obtain ⟨α',ξ,z,hex,_,hzf,hza,hzn,hchart,hpyt⟩ := hsplit x
  have hfE : ⟪f,e⟫=0 := by rw [real_inner_comm]; exact hef
  have hzE : ⟪e,z⟫=0 := by rw [real_inner_comm]; exact ‹⟪z,e⟫=0›
  have hzF : ⟪f,z⟫=0 := by rw [real_inner_comm]; exact hzf
  have hα' : α'=α := by
    dsimp [α]
    conv_rhs => rw [hex]
    have hEe : ⟪e,e⟫=1 := he
    simp only [inner_add_right,real_inner_smul_right,hEe,hef,hzE,mul_one,mul_zero,add_zero]
  have hξ : ξ=⟪thinAxis p n r R h,x⟫ := by
    rw [←hfAxis]
    conv_rhs => rw [hex]
    simp only [inner_add_right,real_inner_smul_right,hfE,hf,hzF,mul_one,mul_zero,zero_add,add_zero]
  have hzP : ⟪z,p 0⟫=0 := by
    rw [hae,real_inner_smul_right] at hza
    exact (mul_eq_zero.mp hza).resolve_left (inv_ne_zero hR.ne')
  have hSz : S^2=ξ^2+‖z‖^2 := by
    rw [hα'] at hpyt
    linarith only [hpyt,hαS]
  have hS2 : 405/1000-α^2≤S^2 := by linarith only [hlim,hαS]
  have hS0 : 0<S := by
    by_contra! ht
    have hz := le_antisymm ht hS0n
    have hαcap : α≤(49/100:ℝ) := by
      obtain ⟨q,hq,_,_,_,hqU⟩ := thin_row_box b
      exact hαU.trans (by simpa [hqU] using (real_height_data hq).2.2.1)
    have hαsq := (sq_le_sq₀ hα0 (by norm_num : (0:ℝ)≤49/100)).2 hαcap
    rw [hz] at hS2
    nlinarith only [hS2,hαsq]
  refine ⟨hS0,hαl,?_⟩
  rw [←hξ]
  by_contra! ht
  let c := (1-r^2-‖x‖^2)/2
  let u := (c-α*(1/(2*r)-r))/S
  have hu : c-α*(1-2*r^2)/(2*r) = S*u := by dsimp only [u]; field_simp [hr.ne',hS0.ne'] <;> ring
  have hu0 : u≤(17/200)*B+1/(200000*S) := by
    apply le_of_mul_le_mul_left _ hS0
    have he1 : S*u=c-α*(1/(2*r)-r) := by dsimp [u]; field_simp
    have he2 : S*((17/200)*B+1/(200000*S))=(17/200)*B*S+1/200000 := by
      field_simp [hS0.ne'] <;> ring
    rw [he1,he2]
    dsimp [c]
    linarith only [hunsafe]
  apply seven_thin_rotation_exclude b hr hrL hrH hR h0 hh hRs ht.1 ht.2 hα0 hαl hαU hS0 hSr hS2 hSz
    hB0 hB hu0 hu.le hw hW hcent hmax hA hn hpN hzn hp hDist hzP
  intro j
  rw [hae,hα'] at hchart
  rw [←hchart]
  have H := hcontact j
  have hp0 : ‖h • n+p j‖^2=r^2 := by
    rw [←real_inner_self_eq_norm_sq]
    have Hn : ⟪p j,n⟫=0 := by rw [real_inner_comm]; exact hpN j
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      hn,hpN j,Hn,mul_one,mul_zero,zero_add,add_zero,real_inner_self_eq_norm_sq (p j),hp j]
    linarith only [hRs]
  rw [norm_sub_sq_real,hp0] at H
  dsimp only [c]
  linarith only [H]

#print axioms thin_unsafe_actual_point
end OSP.Borsuk.ThinCertificate

open scoped RealInnerProductSpace
namespace OSP.Borsuk.ThinCertificate
theorem thin_axis_ready {r R h : ℝ} (p : Fin 7 → E7) (n : E7)
    (hr : 0<r) (hR : 0<R) (hRs : R^2+h^2=r^2)
    (hn : ⟪n,n⟫=1) (hp : ‖p 0‖^2=R^2) (hpN : ⟪n,p 0⟫=0) :
    let e := r⁻¹ • (p 0+h • n)
    let f := thinAxis p n r R h
    ‖e‖=1 ∧ ‖f‖=1 ∧ ⟪e,f⟫=0 := by
  dsimp only
  let e : E7 := r⁻¹ • (p 0+h • n)
  obtain ⟨he,hen,hpole,_⟩ := seven_thin_facet_pole (p 0) (p 0) n hr hR hRs hn hp hp hpN
  obtain ⟨a,f,_,hf,_,hef,heq,hfdef,_⟩ := seven_thin_rotation e n hr hR hRs he hn hen
  have hae : a=R⁻¹ • p 0 := by
    have H : (R/r) • a=(R/r) • (R⁻¹ • p 0) := add_right_cancel (heq.symm.trans hpole)
    exact (smul_right_injective E7 (div_ne_zero hR.ne' hr.ne')) H
  have hfAxis : f=thinAxis p n r R h := by rw [hfdef,hae]; rfl
  change ‖e‖=1 ∧ ‖thinAxis p n r R h‖=1 ∧ ⟪e,thinAxis p n r R h⟫=0
  rw [←hfAxis]
  refine ⟨?_,?_,hef⟩
  · have H : ⟪e,e⟫=1 := he
    rw [real_inner_self_eq_norm_sq] at H
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (H.trans (by norm_num))
  · rw [real_inner_self_eq_norm_sq] at hf
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (hf.trans (by norm_num))

#print axioms thin_axis_ready
end OSP.Borsuk.ThinCertificate
