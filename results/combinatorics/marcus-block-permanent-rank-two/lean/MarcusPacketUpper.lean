import MarcusPacketLower
import MarcusFiniteSpectralUpper
open scoped BigOperators InnerProductSpace
open InnerProductSpace
open OSP.MarcusLarge OSP.MarcusPacket OSP.MarcusCoord OSP.MarcusMass OSP.MarcusSpectral
open OSP.MarcusSpectralMomentBridge OSP.MarcusSpectralPoly OSP.MarcusFiniteSpectralUpper
open OSP.MarcusBaseline
namespace OSP.MarcusPacketUpper
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem packet_identity (a b : ι × Fin 2 → ℂ)
    (hu : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1) :
    (per (packets (gram a b))).re =
      (2:ℝ)^(Fintype.card ι)*(∏ i, mass a b i)*gramPermanent (packetVec a b) := by
  let r := packetRoot a b
  let x := packetVec a b
  let D (i j : ι) := (starRingEnd ℂ) ⟪x i,x j⟫_ℂ
  have hp (i : ι) : 0 < mass a b i := (by norm_num : (0:ℝ)<1/2).trans_le (mass_bounds a b i hu).1
  have hr (i : ι) : r i ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hp i))
  have hc (i : ι) : (starRingEnd ℂ) (r i) = r i := Complex.conj_ofReal _
  have hs (i : ι) : r i*r i = (mass a b i : ℂ) := by
    change ((Real.sqrt (mass a b i):ℝ):ℂ)*((Real.sqrt (mass a b i):ℝ):ℂ) = _
    rw [← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (hp i).le]
  have H : packets (gram a b) = scale D (fun i => 2*r i) r := by
    funext i j
    rw [packets_pair_gram,scale]
    dsimp [D,x,packetVec,coord]
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct,Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ,
      map_add,map_mul,map_div₀]
    simp only [Pi.star_apply]
    simp only [← starRingEnd_apply,starRingEnd_self_apply,map_zero,add_zero,Matrix.cons_val_zero,Matrix.cons_val_succ, map_div₀]
    change 2*gram3 (pktA a) (pktB a b) (pktC b) i j =
      2*r i*(((starRingEnd ℂ) (pktA a j)/(starRingEnd ℂ) (r j))*(pktA a i/r i) +
      (((starRingEnd ℂ) (pktB a b j)/(starRingEnd ℂ) (r j))*(pktB a b i/r i) +
      ((starRingEnd ℂ) (pktC b j)/(starRingEnd ℂ) (r j))*(pktC b i/r i)))*r j
    simp only [hc,gram3]
    field_simp [hr i,hr j]
    <;> ring
  rw [H, per_scale,Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, mul_assoc]
  have Hpr : (∏ x, r x)*(∏ x,r x) = ∏ i, (mass a b i:ℂ) := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [hs]
  rw [← mul_assoc (∏ x, r x), Hpr]
  have W : (per D).re = gramPermanent x := by
    have E : per D = (starRingEnd ℂ) (∑ e : Equiv.Perm ι, ∏ i, ⟪x i,x (e i)⟫_ℂ) := by
      simp only [per,D,map_sum,map_prod]
    rw [E]
    rfl
  rw [← Complex.ofReal_prod, ← show (((2:ℝ)^Fintype.card ι : ℝ):ℂ) = (2:ℂ)^Fintype.card ι by
    push_cast; rfl]
  simp only [Complex.mul_re,Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, W]
  rfl

theorem mass_product (a b : ι × Fin 2 → ℂ)
    (hu : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1) :
    let L := loss Finset.univ (mass a b)
    0 ≤ L ∧ L ≤ 1/2 ∧ (∏ i, mass a b i)=(1-L)^(Fintype.card ι) := by
  let m := Fintype.card ι
  let G := ∏ i, mass a b i
  have hm : (m:ℝ)>0 := by exact_mod_cast Fintype.card_pos
  have g0 : 0 ≤ G := Finset.prod_nonneg (fun i _ => by linarith [(mass_bounds a b i hu).1])
  have g1 : G≤1 := (Finset.prod_le_prod (fun i _ => by linarith [(mass_bounds a b i hu).1])
    (fun i _ => (mass_bounds a b i hu).2)).trans_eq (by simp)
  have gL : (1/2:ℝ)^m≤G := by
    unfold G m
    rw [← Finset.card_univ,← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => by norm_num) (fun i _ => (mass_bounds a b i hu).1)
  have gr : G^(m:ℝ)⁻¹≥1/2 := by
    have H := Real.rpow_le_rpow (by positivity : 0≤(1/2:ℝ)^m) gL (inv_nonneg.mpr hm.le)
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤1/2), mul_inv_cancel₀ hm.ne',Real.rpow_one] at H
    exact H
  have gr1 : G^(m:ℝ)⁻¹≤1 := (Real.rpow_le_rpow g0 g1 (inv_nonneg.mpr hm.le)).trans_eq (Real.one_rpow _)
  change 0 ≤ 1-G^(m:ℝ)⁻¹ ∧ 1-G^(m:ℝ)⁻¹≤1/2 ∧ G=(1-(1-G^(m:ℝ)⁻¹))^m
  refine ⟨by linarith, by linarith, ?_⟩
  rw [sub_sub_cancel,← Real.rpow_natCast,← Real.rpow_mul g0,inv_mul_cancel₀ hm.ne',Real.rpow_one]

theorem packet_upper (a b : ι × Fin 2 → ℂ)
    (hu : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1)
    (hn : Fintype.card ι ≤ 6) :
    let m := Fintype.card ι
    let l := top Finset.univ (packetVec a b)
    let L := loss Finset.univ (mass a b)
    (per (packets (gram a b))).re / (fac m*2^m) ≤
      (1-L)^m * pair m (max l (1/2)) (1-max l (1/2)) := by
  let m := Fintype.card ι
  let l := top Finset.univ (packetVec a b)
  let L := loss Finset.univ (mass a b)
  let U := pair m (max l (1/2)) (1-max l (1/2))
  have J := upper (packetVec a b) (fun i => packet_unit a b i hu) Fintype.card_pos hn
  change gramPermanent (packetVec a b) ≤ fac m*U at J
  obtain ⟨hl,hh,G⟩ := mass_product a b hu
  change (∏ i, mass a b i)=(1-L)^m at G
  have H := mul_le_mul_of_nonneg_left J
    (mul_nonneg (by positivity) (pow_nonneg (by linarith : 0≤1-L) m) : 0 ≤ (2:ℝ)^m*(1-L)^m)
  change _ ≤ (1-L)^m*U
  rw [packet_identity a b hu,G]
  apply (div_le_iff₀ (by positivity [fac_pos m] : 0 < fac m*2^m)).mpr
  convert H using 1 <;> ring

#print axioms packet_upper
#print axioms packet_identity
#print axioms mass_product
end
end OSP.MarcusPacketUpper
