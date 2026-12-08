import PalCircumcontactProjectionFull

namespace OSP.PalCircumcontact
open Set MeasureTheory
open scoped Pointwise
theorem horizontal_cone_volume {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (hF : Module.finrank ℝ F=2) (K : Set (F×ℝ)) (hK : Convex ℝ K)
    (P : Set F) (hP : MeasurableSet P) (d : ℝ) (hd : 0<d)
    (hbase : ∀ v∈P, (v,0)∈K) (hvertex : ((0:F),d)∈K) :
    ENNReal.ofReal (d/3)*volume P ≤ volume (K ∩ {z : F×ℝ | 0<z.2}) := by
  rw [←projectionRegion_volume hF P hP d hd]
  apply measure_mono
  intro z hz
  obtain ⟨hz,hv⟩ := hz
  let r := z.2/d
  have hr : 0≤r := div_nonneg hz.1.le hd.le
  have hr1 : r<1 := (div_lt_one hd).2 hz.2
  have hc : 0≤1-r := (sub_pos.mpr hr1).le
  let v : F := (1-r)⁻¹ • z.1
  have h : (1-r) • (v,(0:ℝ)) + r • ((0:F),d) ∈ K :=
    hK (hbase v hv) hvertex hc hr (by ring)
  have h0 : (1-r) • v + r • (0:F)=z.1 := by
    simp [v,smul_smul,mul_inv_cancel₀ (sub_pos.mpr hr1).ne']
  have h1 : (1-r)*(0:ℝ)+r*d=z.2 := by simp [r,div_mul_cancel₀ _ hd.ne']
  have hx : (1-r) • (v,(0:ℝ)) + r • ((0:F),d) = z := Prod.ext h0 h1
  exact ⟨hx ▸ h,hz.1⟩

noncomputable def frustumPoly (d A B C z : ℝ) :=
  (1-z/d)^2*A + (1-z/d)*(z/d)*B + (z/d)^2*C

theorem frustum_quadrature (d A B C : ℝ) (hd : 0<d) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) :
    (∫⁻ z in Ioo (0:ℝ) d, ENNReal.ofReal (frustumPoly d A B C z)) =
      ENNReal.ofReal (d/3*(A+B/2+C)) := by
  have hf : Continuous (frustumPoly d A B C) := by unfold frustumPoly; fun_prop
  have hi : IntegrableOn (frustumPoly d A B C) (Ioo 0 d) :=
    (hf.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have h_nn : 0≤ᵐ[(volume : Measure ℝ).restrict (Ioo 0 d)] (frustumPoly d A B C) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have ht : 0≤z/d := div_nonneg hz.1.le hd.le
    have ht' : 0≤1-z/d := sub_nonneg.mpr ((div_le_iff₀ hd).2 (by simpa using hz.2.le))
    unfold frustumPoly
    positivity
  rw [←ofReal_integral_eq_lintegral_ofReal hi h_nn]
  congr 1
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le hd.le]
  have he : ∀ t : ℝ, frustumPoly d A B C t =
        A+((B-2*A)/d)*t+((A-B+C)/d^2)*t^2 := by
    intro t; unfold frustumPoly; field_simp; ring
  simp_rw [he]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
  · have j := integral_pow (a:=0) (b:=d) (n:=1)
    simp only [pow_one] at j
    rw [j,integral_pow]
    simp
    field_simp
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

def ParallelAreaLaw {F : Type*} [NormedAddCommGroup F] [MeasureSpace F]
    (P : Set F) (area perimeter : ℝ) : Prop :=
  ∀ r : ℝ, 0≤r → volume (P+Metric.closedBall 0 r)=ENNReal.ofReal (area+perimeter*r+Real.pi*r^2)

theorem horizontal_frustum_volume {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (hF : Module.finrank ℝ F=2) (K : Set (F×ℝ)) (hK : Convex ℝ K) (hKm : IsCompact K)
    (P : Set F) (d r A p : ℝ) (c : F) (hd : 0<d) (hr : 0≤r) (hA : 0≤A) (hp : 0≤p)
    (hSteiner : ParallelAreaLaw P A p)
    (hbase : ∀ v∈P, (v,0)∈K) (hTop : ∀ v∈Metric.closedBall c r, (v,d)∈K) :
    ENNReal.ofReal (d/3*(A+p*r/2+Real.pi*r^2)) ≤ volume (K ∩ {z : F×ℝ | 0<z.2}) := by
  have hms : MeasurableSet (K ∩ {z : F×ℝ | 0<z.2}) := hKm.measurableSet.inter
    (measurable_snd measurableSet_Ioi)
  show _ ≤ ((volume : Measure F).prod (volume : Measure ℝ)) _
  rw [Measure.prod_apply_symm hms]
  rw [←frustum_quadrature d A (p*r) (Real.pi*r^2) hd hA (by positivity)
    (mul_nonneg Real.pi_pos.le (sq_nonneg _)),←lintegral_indicator measurableSet_Ioo]
  apply lintegral_mono
  intro z
  by_cases hz : z∈Ioo (0:ℝ) d
  · rw [indicator_of_mem hz]
    let t := z/d
    let s := 1-t
    have ht : 0<t := div_pos hz.1 hd
    have hs : 0<s := sub_pos.mpr ((div_lt_one hd).2 hz.2)
    let q := t*r/s
    have hq : 0≤q := div_nonneg (mul_nonneg ht.le hr) hs.le
    let X := s • (P + Metric.closedBall (0:F) q)
    let W := (fun x : F => t • c + x) '' X
    have hW : W ⊆ (fun x : F => (x,z)) ⁻¹' (K ∩ {z : F×ℝ | 0<z.2}) := by
      rintro _ ⟨_,⟨_,⟨a,ha,w,hw,rfl⟩,rfl⟩,rfl⟩
      let b := c+(s/t) • w
      have hn : ‖w‖≤q := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
      have hb : b ∈ Metric.closedBall c r := by
        change dist (c+(s/t) • w) c ≤ r
        rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hs.le ht.le)]
        have h := mul_le_mul_of_nonneg_left hn (div_nonneg hs.le ht.le)
        have hEq : s/t*q=r := by dsimp [q]; field_simp
        exact h.trans_eq hEq
      have hh := hK (hbase a ha) (hTop b hb) hs.le ht.le (by dsimp [s]; ring : s+t=1)
      have hd1 : s*(0:ℝ)+t*d=z := by simp [t,div_mul_cancel₀ _ hd.ne']
      have hx : s • a+t • b=t • c+s • (a+w) := by
        simp only [b,smul_add,smul_smul]
        have ht' : t*(s/t)=s := by field_simp
        rw [ht']; abel
      exact ⟨by simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,hx,hd1] using hh,hz.1⟩
    have hmeasure := measure_mono (μ:=volume) hW
    apply le_trans ?_ hmeasure
    have hWvol : volume W=volume X := by
      have he : W=(fun x : F => x-t • c) ⁻¹' X := by
        ext x
        change (∃ y∈X, t • c+y=x) ↔ x-t • c∈X
        constructor
        · rintro ⟨y,hy,rfl⟩; simpa [add_comm] using hy
        · intro h; exact ⟨_,h,by abel⟩
      rw [he]
      simpa only [sub_eq_add_neg] using (measure_preimage_add_right (μ:=(volume : Measure F)) (-(t • c)) X)
    rw [hWvol]
    change _ ≤ volume (s • (P + Metric.closedBall 0 q))
    rw [MeasureTheory.Measure.addHaar_smul_of_nonneg volume hs.le,hF,hSteiner q hq,
      ←ENNReal.ofReal_mul (sq_nonneg s)]
    apply ENNReal.ofReal_le_ofReal
    change frustumPoly d A (p*r) (Real.pi*r^2) z ≤ s^2*(A+p*q+Real.pi*q^2)
    have hEq : frustumPoly d A (p*r) (Real.pi*r^2) z = s^2*(A+p*q+Real.pi*q^2) := by
      change s^2*A+s*t*(p*r)+t^2*(Real.pi*r^2)=_
      dsimp [q]
      field_simp
    exact hEq.le
  · simp [hz]

#print axioms horizontal_frustum_volume
#print axioms horizontal_cone_volume
end OSP.PalCircumcontact
