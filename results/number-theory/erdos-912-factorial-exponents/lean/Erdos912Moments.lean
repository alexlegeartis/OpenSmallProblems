import Erdos912Base
namespace OSP.Erdos912
open Filter Set
open scoped BigOperators Topology
noncomputable section

def poolSize (C : ℝ) (n : ℕ) : ℕ := ⌈C*la n⌉₊+1
def weightedShapeWindow (C a b : ℝ) (r n : ℕ) : ℝ :=
  ∑ D ∈ anchoredPool (poolSize C n) r, binHit n (anchorIndex a n) (anchorIndex b n) D
def normMomentScale (r n : ℕ) : ℝ := xa n*(la n)^(r-1)
def cellProfile (r : ℕ) (s : ℝ) : ℝ := s^(2*(r-1))/(r.factorial:ℝ)

theorem poolSize_tends (C : ℝ) (hC : 0 < C) : Tendsto (poolSize C) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(la_tends.const_mul_atTop hC).eventually_ge_atTop (b:ℝ)] with n hn
  have h := hn.trans (Nat.le_ceil (C*la n))
  have hb : b ≤ ⌈C*la n⌉₊ := by exact_mod_cast h
  exact hb.trans (Nat.le_succ _)

theorem poolSize_bounds (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, (poolSize C n:ℝ) ≤ (C+2)*la n ∧
      ∀ r D, D ∈ anchoredPool (poolSize C n) r →
        D.card = r ∧ (∀ d ∈ D, (d:ℝ) ≤ (C+2)*la n) ∧ (diameter D:ℝ) ≤ (C+2)*la n := by
  filter_upwards [xa_eventually] with n hn
  have h1 : 1 ≤ la n := hn.1
  have hc := Nat.ceil_lt_add_one (show 0 ≤ C*la n by positivity)
  have hN : (poolSize C n:ℝ) ≤ (C+2)*la n := by
    unfold poolSize
    push_cast
    nlinarith only [hc,h1]
  refine ⟨hN,?_⟩
  intro r D hD
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD).1
  have hsub' : ∀ d ∈ D, d ≤ poolSize C n := fun d hd => (Finset.mem_range.mp (hsub hd)).le
  exact ⟨hcard,fun d hd => (by exact_mod_cast hsub' d hd : (d:ℝ) ≤ poolSize C n).trans hN,
    (show (diameter D:ℝ) ≤ poolSize C n by exact_mod_cast (Finset.sup_le_iff.mpr hsub' : diameter D ≤ poolSize C n)).trans hN⟩

theorem pool_mass_normal_bound (GM : GallagherMean) (r : ℕ) (hr : 0 < r) (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop,
      (∑ D ∈ anchoredPool (poolSize C n) r, singularSeries D) ≤ K*(la n)^(r-1) := by
  obtain ⟨W,hW,hw⟩ := shape_mass_bound GM r hr (poolSize C) (poolSize_tends C hC)
  refine ⟨1+W*(C+2)^(r-1),by linarith only [mul_nonneg hW (pow_nonneg (by linarith : 0 ≤ C+2) (r-1))],?_⟩
  filter_upwards [hw,poolSize_bounds C hC,xa_eventually] with n hw hp hx
  apply hw.trans
  have hb := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (poolSize C n)) hp.1 (r-1)
  rw [mul_pow] at hb
  calc
    _ ≤ W*((C+2)^(r-1)*(la n)^(r-1)) := mul_le_mul_of_nonneg_left hb hW
    _ ≤ _ := by
      have h0 : 0 ≤ (la n)^(r-1) := pow_nonneg (zero_le_one.trans hx.1) _
      linarith only [h0,show (1+W*(C+2)^(r-1))*(la n)^(r-1) =
        (la n)^(r-1)+W*((C+2)^(r-1)*(la n)^(r-1)) by ring]

theorem anchorIndex_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ᶠ n : ℕ in atTop,
      a/2*xa n ≤ (anchorIndex a n:ℝ) ∧ (anchorIndex b n:ℝ) ≤ (b+1)*xa n := by
  have hmin := (anchorIndex_rel a ha).eventually_const_le (show a/2 < a by linarith)
  have hmax := (anchorIndex_rel b (ha.trans_le hab)).eventually_le_const (show b < b+1 by linarith)
  filter_upwards [hmin,hmax,xa_eventually] with n hl hu hn
  exact ⟨(le_div_iff₀ hn.2.1).1 hl,(div_le_iff₀ hn.2.1).1 hu⟩

#print axioms pool_mass_normal_bound

theorem weighted_one_cell
    (HL : CompactHL) (ME : MertensUpper) (VD : WeylVdCInput) (KL : FirstDerivativeSum)
    (ET : WeightedErdosTuran) (GM : GallagherMean) (r : ℕ) (hr : 0 < r)
    (a b C : ℝ) (ha : 0 < a) (hab : a ≤ b) (hC : 0 < C) (hCb : b^2 ≤ C) :
    ∀ ζ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      (b-a)*cellProfile r a-ζ ≤ weightedShapeWindow C a b r n/normMomentScale r n ∧
      weightedShapeWindow C a b r n/normMomentScale r n ≤ (b-a)*cellProfile r b+ζ := by
  intro ζ hζ
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨K,hK,hMass⟩ := pool_mass_normal_bound GM r hr C hC
  let η := ζ/(4*(b+2)*K)
  have hη : 0 < η := by unfold η; positivity
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hetaK : η*(b+2)*K = ζ/4 := by unfold η; field_simp
  obtain ⟨E,hE,hrect⟩ := boundary_phase_rectangles HL ME VD KL ET r 2 hr (a/2) (b+1) (C+2) η
    (by positivity) (by positivity) (by positivity) hη
  have hA := anchorIndex_length ha hab
  have hP (s : ℝ) (hs : 0 < s) (hsb : s ≤ b) :
      Tendsto (fun n => (∑ D ∈ anchoredPool (poolSize C n) r, profileFn (diameter D) (la n) s*singularSeries D)/
        (la n)^(r-1)) atTop (𝓝 (cellProfile r s)) := by
    apply averaged_profile_limit GM r hr (poolSize C) s hs
    filter_upwards [xa_eventually] with n hn
    exact (Nat.ceil_le_ceil (by
      have hs0 : s^2 ≤ C := (pow_le_pow_left₀ hs.le hsb _).trans hCb
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs0) (zero_le_one.trans hn.1)])).trans (Nat.le_succ _)
  have hLeft := hA.mul (hP a ha hab)
  have hRight := hA.mul (hP b hb le_rfl)
  have hsmallϵ : ∀ᶠ n : ℕ in atTop, (C+2)^2*la n/(a^3*xa n) ≤ η := by
    have h := (logpow_negligible 1 1 (by norm_num)).const_mul ((C+2)^2/a^3)
    simp only [mul_zero,Real.rpow_one] at h
    filter_upwards [h.eventually_le_const hη] with n hn
    exact (show (C+2)^2*la n/(a^3*xa n) = ((C+2)^2/a^3)*(la n/xa n) by ring).le.trans hn
  have hsmallErr : ∀ᶠ n : ℕ in atTop, E*(C+2)^r/la n ≤ ζ/4 := by
    have h := (tendsto_inv_atTop_zero.comp la_tends).const_mul (E*(C+2)^r)
    simp only [mul_zero] at h
    filter_upwards [h.eventually_le_const (show 0<ζ/4 by positivity)] with n hn
    exact (show E*(C+2)^r/la n = (E*(C+2)^r)*((fun x : ℝ => x⁻¹) ∘ la) n by rfl).le.trans hn
  have hLeftE := hLeft.eventually_const_le (show (b-a)*cellProfile r a-ζ/2 < (b-a)*cellProfile r a by linarith)
  have hRightE := hRight.eventually_le_const (show (b-a)*cellProfile r b < (b-a)*cellProfile r b+ζ/2 by linarith)
  filter_upwards [hMass,hrect,poolSize_bounds C hC,xa_eventually,anchorIndex_membership ha hab,
    anchorIndex_bounds ha hab,hsmallϵ,hsmallErr,hLeftE,hRightE] with n hMassn hrectn hpool hX hmem hidx hsmallϵ hsmallErr hLeftE hRightE
  let X := xa n
  let L := la n
  let u := anchorIndex a n
  let v := anchorIndex b n
  let Q := poolSize C n
  have hX0 : 0 < X := hX.2.1
  have hL0 : 0 < L := zero_lt_one.trans_le hX.1
  have huv : u ≤ v := anchorIndex_monotone n hab
  have hlen : 0 ≤ (v:ℝ)-u := sub_nonneg.mpr (by exact_mod_cast huv)
  have hlen' : (v:ℝ)-u ≤ (b+1)*X := hidx.2.trans' (sub_le_self _ (Nat.cast_nonneg _))
  have hden : 0 < X*L^(r-1) := by positivity
  have each (D : Finset ℕ) (hD : D ∈ anchoredPool Q r) :
      profileFn (diameter D) L a*singularSeries D*((v:ℝ)-u)-
        (E*X/L^2 + (η*X+η*((v:ℝ)-u))*singularSeries D) ≤ binHit n u v D ∧
      binHit n u v D ≤ profileFn (diameter D) L b*singularSeries D*((v:ℝ)-u)+
        (E*X/L^2 + (η*X+η*((v:ℝ)-u))*singularSeries D) := by
    obtain ⟨hrD,hDsh,hDdiam⟩ := hpool.2 r D hD
    have hcell := single_cell_sandwich n u v D a b L X (C+2) η hX0 hL0 ha hab (by positivity)
      hX.2.2.1 hsmallϵ huv hDdiam (fun i hi =>
        let hx := (hmem i).1 hi
        ⟨hx.1,hx.2.le⟩)
      (fun t ht => hrectn D u v hrD huv hidx.1 hidx.2 hDsh t 1 ht.1 ht.2 le_rfl)
    convert hcell using 1 <;> dsimp only [X,L] <;> ring_nf
  have hs := sum_cell_bounds Q r n u v a b L (E*X/L^2) (η*X+η*((v:ℝ)-u)) each
  have herrA : ((anchoredPool Q r).card:ℝ)*(E*X/L^2)/(X*L^(r-1)) ≤ ζ/4 := by
    have hcard : ((anchoredPool Q r).card:ℝ) ≤ ((C+2)*L)^r := by
      have hc0 : ((anchoredPool Q r).card:ℝ) ≤ (Q:ℝ)^r := by exact_mod_cast anchoredPool_card_bound Q r
      exact hc0.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hpool.1 _)
    calc
      _ ≤ ((C+2)*L)^r*(E*X/L^2)/(X*L^(r-1)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity)) hden.le
      _ = E*(C+2)^r/L := by
        rw [mul_pow,show L^r = L^(r-1)*L by conv_lhs => rw [← Nat.sub_add_cancel hr,pow_succ]]
        field_simp
      _ ≤ _ := hsmallErr
  have herrB : (η*X+η*((v:ℝ)-u))*(∑ D ∈ anchoredPool Q r, singularSeries D)/(X*L^(r-1)) ≤ ζ/4 := by
    have hl : η*X+η*((v:ℝ)-u) ≤ η*(b+2)*X := by nlinarith only [mul_le_mul_of_nonneg_left hlen' hη.le]
    have hsm : 0 ≤ ∑ D ∈ anchoredPool Q r, singularSeries D := Finset.sum_nonneg fun _ _ => singular_nonnegative _
    calc
      _ ≤ (η*(b+2)*X)*(K*L^(r-1))/(X*L^(r-1)) := by
        apply div_le_div_of_nonneg_right _ hden.le
        exact mul_le_mul hl hMassn hsm (by positivity)
      _ = η*(b+2)*K := by field_simp
      _ = _ := hetaK
  have herr : (((anchoredPool Q r).card:ℝ)*(E*X/L^2)+(η*X+η*((v:ℝ)-u))*(∑ D ∈ anchoredPool Q r, singularSeries D))/(X*L^(r-1)) ≤ ζ/2 := by
    rw [add_div]
    linarith only [herrA,herrB]
  change (b-a)*cellProfile r a-ζ ≤ (∑ D ∈ anchoredPool Q r, binHit n u v D)/(X*L^(r-1)) ∧ _
  constructor
  · have hh := div_le_div_of_nonneg_right hs.1 hden.le
    rw [sub_div] at hh
    rw [show ∀ c d : ℝ, c*d/(X*L^(r-1))=(c/X)*(d/L^(r-1)) by intro c d; ring] at hh
    linarith only [hLeftE,herr,hh]
  · have hh := div_le_div_of_nonneg_right hs.2 hden.le
    rw [add_div] at hh
    rw [show ∀ c d : ℝ, c*d/(X*L^(r-1))=(c/X)*(d/L^(r-1)) by intro c d; ring] at hh
    change (∑ D ∈ anchoredPool Q r, binHit n u v D)/(X*L^(r-1)) ≤ _
    linarith only [hRightE,herr,hh]

#print axioms weighted_one_cell

end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set
open scoped BigOperators Topology
noncomputable section

def profilePrimitive (r : ℕ) (s : ℝ) : ℝ :=
  s^(2*(r-1)+1)/((2*(r-1)+1:ℕ)* (r.factorial:ℝ))

theorem profile_chord (r : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y-x)*cellProfile r x ≤ profilePrimitive r y-profilePrimitive r x ∧
    profilePrimitive r y-profilePrimitive r x ≤ (y-x)*cellProfile r y := by
  classical
  let k := 2*(r-1)
  have hh : 0 ≤ y-x := sub_nonneg.mpr hxy
  have hy := hx.trans hxy
  have hf : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hk : (0:ℝ) < (k+1:ℕ) := by positivity
  have hsum : (∑ i ∈ Finset.range (k+1), y^i*x^(k-i))*(y-x) = y^(k+1)-x^(k+1) := by
    simpa only [Nat.add_sub_cancel] using geom_sum₂_mul y x (k+1)
  have hb (i : ℕ) (hi : i ∈ Finset.range (k+1)) : x^k ≤ y^i*x^(k-i) ∧ y^i*x^(k-i) ≤ y^k := by
    have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have he : i+(k-i)=k := Nat.add_sub_of_le hi'
    constructor
    · exact (show x^k = x^i*x^(k-i) by rw [← pow_add,he]).le.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy i) (pow_nonneg hx _))
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy (k-i)) (pow_nonneg hy _)).trans_eq
        (by rw [← pow_add,he])
  have hL := Finset.sum_le_sum (fun i hi => (hb i hi).1)
  have hR := Finset.sum_le_sum (fun i hi => (hb i hi).2)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hL hR
  change (y-x)*(x^k/(r.factorial:ℝ)) ≤ y^(k+1)/((k+1:ℕ)*(r.factorial:ℝ))-x^(k+1)/((k+1:ℕ)*(r.factorial:ℝ)) ∧
    y^(k+1)/((k+1:ℕ)*(r.factorial:ℝ))-x^(k+1)/((k+1:ℕ)*(r.factorial:ℝ)) ≤ (y-x)*(y^k/(r.factorial:ℝ))
  simp only [← sub_div,← hsum]
  have hhL := mul_le_mul_of_nonneg_right hL hh
  have hhR := mul_le_mul_of_nonneg_right hR hh
  constructor
  · apply (le_div_iff₀ (mul_pos hk hf)).2
    convert hhL using 1 <;> field_simp
  · change _ ≤ (y-x)*(y^k/(r.factorial:ℝ))
    apply (div_le_iff₀ (mul_pos hk hf)).2
    convert hhR using 1 <;> field_simp

theorem binHit_add (n u v w : ℕ) (D : Finset ℕ) (huv : u ≤ v) (hvw : v ≤ w) :
    binHit n u v D + binHit n v w D = binHit n u w D := by
  classical
  let f := fun i : ℕ => if n/(i+2) = n/(i+2+diameter D) then tupleWeight D (i+2) else 0
  simp only [binHit, Finset.sum_filter]
  change (∑ i ∈ Finset.Ico u v, f i) + (∑ i ∈ Finset.Ico v w, f i) = ∑ i ∈ Finset.Ico u w, f i
  rw [Finset.sum_Ico_eq_sub _ huv,Finset.sum_Ico_eq_sub _ hvw,Finset.sum_Ico_eq_sub _ (huv.trans hvw)]
  ring

theorem weightedShapeWindow_add (n r : ℕ) (C a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    weightedShapeWindow C a b r n + weightedShapeWindow C b c r n = weightedShapeWindow C a c r n := by
  unfold weightedShapeWindow
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro D hD
  exact binHit_add n _ _ _ D (anchorIndex_monotone n hab) (anchorIndex_monotone n hbc)

#print axioms profile_chord
#print axioms weightedShapeWindow_add
end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set
open scoped BigOperators Topology
noncomputable section

theorem weighted_window_limit
    (HL : CompactHL) (ME : MertensUpper) (VD : WeylVdCInput) (KL : FirstDerivativeSum)
    (ET : WeightedErdosTuran) (GM : GallagherMean) (r : ℕ) (hr : 0 < r)
    (a b C : ℝ) (ha : 0 < a) (hab : a ≤ b) (hC : 0 < C) (hCb : b^2 ≤ C) :
    Tendsto (fun n : ℕ => weightedShapeWindow C a b r n/normMomentScale r n)
      atTop (𝓝 (profilePrimitive r b-profilePrimitive r a)) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm : MonotoneOn (cellProfile r) (Ici (0:ℝ)) := by
    intro x hx y hy hxy
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy _) (Nat.cast_nonneg _)
  let W := cellProfile r b-cellProfile r a
  have hW : 0 ≤ W := sub_nonneg.mpr (hm ha.le (ha.le.trans hab) hab)
  obtain ⟨K,hK⟩ := exists_nat_gt (4*(b-a)*W/ε)
  let k := K+1
  have hk : 0 < (k:ℝ) := by positivity
  let δ := (b-a)/(k:ℝ)
  let ζ := ε/(4*(k:ℝ))
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hab) hk.le
  have hζ : 0 < ζ := by positivity
  have hthin : δ*W < ε/4 := by
    have hp : 4*(b-a)*W/ε < (k:ℝ) := hK.trans (by dsimp [k]; norm_cast; omega)
    have hp' := (div_lt_iff₀ hε).1 hp
    have hh := (mul_lt_mul_of_pos_left ((div_lt_iff₀ hk).2 (show (b-a)*W < ε/4*(k:ℝ) by linarith only [hp'])) (show 0< (1:ℝ) by norm_num))
    simpa [δ,div_mul_eq_mul_div] using hh
  let g := fun i : ℕ => a+δ*(i:ℝ)
  have hg0 : g 0 = a := by simp [g]
  have hgk : g k = b := by dsimp [g,δ]; rw [div_mul_cancel₀ _ hk.ne']; ring
  have step (i : ℕ) : g (i+1)-g i=δ := by simp only [g,Nat.cast_add,Nat.cast_one]; ring
  have hgm : Monotone g := fun i j hij => add_le_add_right (mul_le_mul_of_nonneg_left (show (i:ℝ) ≤ (j:ℝ) by exact_mod_cast hij) hδ) _
  have hAll : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range k,
      (g (i+1)-g i)*cellProfile r (g i)-ζ ≤ weightedShapeWindow C (g i) (g (i+1)) r n/normMomentScale r n ∧
      weightedShapeWindow C (g i) (g (i+1)) r n/normMomentScale r n ≤
        (g (i+1)-g i)*cellProfile r (g (i+1))+ζ := by
    rw [Finset.eventually_all]
    intro i hi
    have ha' : 0 < g i := ha.trans_le (hg0 ▸ hgm (Nat.zero_le i))
    have hb' : g (i+1) ≤ b := hgk ▸ hgm (Finset.mem_range.mp hi)
    apply weighted_one_cell HL ME VD KL ET GM r hr _ _ C ha' (hgm (Nat.le_succ i)) hC _ ζ hζ
    exact (pow_le_pow_left₀ (ha'.le.trans (hgm (Nat.le_succ i))) hb' 2).trans hCb
  filter_upwards [hAll] with n hn
  let wl := fun i => weightedShapeWindow C (g i) (g (i+1)) r n/normMomentScale r n
  let p := fun i => cellProfile r (g i)
  let q := fun i => profilePrimitive r (g i)
  have hTel (m : ℕ) : ∑ i ∈ Finset.range m, (q (i+1)-q i) = q m-q 0 := by
    induction m with
    | zero => simp
    | succ j hj => rw [Finset.sum_range_succ,hj]; ring
  have hGap (m : ℕ) : ∑ i ∈ Finset.range m, (p (i+1)-p i) = p m-p 0 := by
    induction m with
    | zero => simp
    | succ j hj => rw [Finset.sum_range_succ,hj]; ring
  have hwnil : weightedShapeWindow C a a r n = 0 := by simp [weightedShapeWindow,binHit]
  have hSumW (m : ℕ) : ∑ i ∈ Finset.range m, wl i = weightedShapeWindow C a (g m) r n/normMomentScale r n := by
    induction m with
    | zero => rw [hg0,hwnil]; simp
    | succ j hj =>
      rw [Finset.sum_range_succ,hj]
      dsimp only [wl]
      rw [← add_div,weightedShapeWindow_add n r C a (g j) (g (j+1)) (hg0 ▸ hgm (Nat.zero_le j)) (hgm (Nat.le_succ j))]
  have weights (i : ℕ) (hi : i ∈ Finset.range k) : δ*p i-ζ ≤ wl i ∧ wl i ≤ δ*p (i+1)+ζ := by
    simpa only [step] using hn i hi
  have bounds (i : ℕ) (hi : i ∈ Finset.range k) : δ*p i ≤ q (i+1)-q i ∧ q (i+1)-q i ≤ δ*p (i+1) := by
    simpa only [step] using profile_chord r (ha.le.trans (hg0 ▸ hgm (Nat.zero_le i))) (hgm (Nat.le_succ i))
  have hdiffL := Finset.sum_le_sum (fun i hi => show (q (i+1)-q i)-wl i ≤ δ*(p (i+1)-p i)+ζ by
    linarith only [(weights i hi).1,(bounds i hi).2,mul_sub δ (p (i+1)) (p i)])
  have hdiffR := Finset.sum_le_sum (fun i hi => show wl i-(q (i+1)-q i) ≤ δ*(p (i+1)-p i)+ζ by
    linarith only [(weights i hi).2,(bounds i hi).1,mul_sub δ (p (i+1)) (p i)])
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul,hGap,hTel,hSumW] at hdiffL hdiffR
  have hh₁ : q k-q 0 = profilePrimitive r b-profilePrimitive r a := by simp [q,hgk,hg0]
  have hh₂ : p k-p 0 = W := by simp [p,hgk,hg0,W]
  rw [hgk,hh₁,hh₂] at hdiffL hdiffR
  have hc : (k:ℝ)*ζ = ε/4 := by dsimp [ζ]; field_simp
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> linarith only [hdiffL,hdiffR,hthin,hc,hε]

#print axioms weighted_window_limit
end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set
open scoped BigOperators Topology
noncomputable section

theorem bin_width_uniform (b : ℝ) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ p d : ℕ, 0 < p → (p:ℝ) ≤ b*xa n →
      n/p = n/(p+d) → (d:ℝ) ≤ 2*b^2*la n := by
  have hthin : ∀ᶠ n : ℕ in atTop, 2*b*la n/xa n ≤ 1 := by
    have ht := (logpow_negligible 1 1 (by norm_num)).const_mul (2*b)
    simp only [Real.rpow_one,mul_zero] at ht
    filter_upwards [ht.eventually_le_const (show (0:ℝ)<1 by norm_num)] with n hn
    simpa [mul_div_assoc] using hn
  filter_upwards [xa_eventually,hthin] with n hn hthin
  intro p d hp hpx hk
  let k := n/p
  have hkp : (n:ℝ) < ((k:ℝ)+1)*p := by
    exact_mod_cast (mul_comm p (k+1) ▸ (Nat.lt_mul_div_succ n hp : n < p*(k+1)))
  have hkq : (k:ℝ)*((p:ℝ)+d) ≤ n := by
    have h := Nat.div_mul_le_self n (p+d)
    rw [← hk] at h
    exact_mod_cast h
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hL : 0 < la n := zero_lt_one.trans_le hn.1
  have hnX : (n:ℝ) = (xa n)^2/la n := (eq_div_iff hL.ne').2 hn.2.2.1.symm
  have hbX : 0 < b*xa n := mul_pos hb hn.2.1
  have hn' : (n:ℝ) < ((k:ℝ)+1)*(b*xa n) :=
    hkp.trans_le (mul_le_mul_of_nonneg_left hpx (by positivity))
  have hnk : xa n < ((k:ℝ)+1)*(b*la n) := by
    rw [hnX, div_lt_iff₀ hL] at hn'
    apply lt_of_mul_lt_mul_left _ hn.2.1.le
    calc
      xa n * xa n = (xa n)^2 := by ring
      _ < ((k:ℝ)+1)*(b*xa n)*la n := hn'
      _ = xa n*(((k:ℝ)+1)*(b*la n)) := by ring
  have hhalf : 2*b*la n ≤ xa n := (div_le_iff₀ hn.2.1).1 hthin |>.trans_eq (one_mul _)
  have hk2 : xa n/2 < (k:ℝ)*(b*la n) := by
    linarith only [hnk,hhalf,show ((k:ℝ)+1)*(b*la n)=(k:ℝ)*(b*la n)+b*la n by ring]
  have hkd : (k:ℝ)*d ≤ p := by
    linarith only [hkp,hkq,show (k:ℝ)*((p:ℝ)+d)=(k:ℝ)*p+(k:ℝ)*d by ring,
      show ((k:ℝ)+1)*p=(k:ℝ)*p+p by ring]
  apply le_of_mul_le_mul_left _ hn.2.1
  calc
    xa n*(d:ℝ) ≤ (2*((k:ℝ)*(b*la n)))*(d:ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hk2]) (Nat.cast_nonneg _)
    _ = (2*b*la n)*((k:ℝ)*d) := by ring
    _ ≤ (2*b*la n)*(b*xa n) := mul_le_mul_of_nonneg_left (hkd.trans hpx) (by positivity)
    _ = xa n*(2*b^2*la n) := by ring

#print axioms bin_width_uniform
end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set
open scoped BigOperators Topology ArithmeticFunction.vonMangoldt
noncomputable section
open Classical

def primeWindow (a b : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter (fun p => p.Prime ∧ (p:ℝ)/xa n ∈ Ico a b)

def primeWindowBin (a b : ℝ) (n k : ℕ) : Finset ℕ :=
  (primeWindow a b n).filter (fun p => n/p = k)

def chosenPrimeSets (a b : ℝ) (r n : ℕ) : Finset (Finset ℕ) :=
  ((primeWindow a b n).powersetCard r).filter
    (fun S => ∃ k ≤ n, ∀ p ∈ S, n/p = k)

def countMoment (a b : ℝ) (r n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n+1), (primeWindowBin a b n k).card.choose r

theorem countMoment_as_subsets (a b : ℝ) (r n : ℕ) (hr : 0 < r) :
    countMoment a b r n = (chosenPrimeSets a b r n).card := by
  let F := fun k => (primeWindowBin a b n k).powersetCard r
  have hD : ∀ i ∈ Finset.range (n+1), ∀ j ∈ Finset.range (n+1), i ≠ j → Disjoint (F i) (F j) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro S hSi hSj
    obtain ⟨hsubi,hcard⟩ := Finset.mem_powersetCard.mp hSi
    have hsubj := (Finset.mem_powersetCard.mp hSj).1
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (hcard ▸ hr)
    exact hij ((Finset.mem_filter.mp (hsubi hp)).2.symm.trans (Finset.mem_filter.mp (hsubj hp)).2)
  have hEq : (Finset.range (n+1)).biUnion F = chosenPrimeSets a b r n := by
    ext S
    simp only [Finset.mem_biUnion, F, Finset.mem_powersetCard, chosenPrimeSets, Finset.mem_filter]
    constructor
    · rintro ⟨k,hk,hS,hr'⟩
      exact ⟨⟨fun p hp => (Finset.mem_filter.mp (hS hp)).1,hr'⟩,k,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), fun p hp => (Finset.mem_filter.mp (hS hp)).2⟩
    · rintro ⟨⟨hS,hr'⟩,k,hk,hval⟩
      exact ⟨k,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk),
        fun p hp => Finset.mem_filter.mpr ⟨hS hp,hval p hp⟩,hr'⟩
  rw [← hEq, Finset.card_biUnion hD]
  simp [F,countMoment]

#print axioms countMoment_as_subsets
end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set
open scoped BigOperators Topology ArithmeticFunction.vonMangoldt
noncomputable section
open Classical

def anchorPairs (C a b : ℝ) (r n : ℕ) : Finset (Finset ℕ × ℕ) :=
  (anchoredPool (poolSize C n) r ×ˢ Finset.Ico (anchorIndex a n) (anchorIndex b n)).filter
    (fun q => n/(q.2+2) = n/(q.2+2+diameter q.1))

def anchoredPrimePairs (C a b : ℝ) (r n : ℕ) : Finset (Finset ℕ × ℕ) :=
  (anchorPairs C a b r n).filter (fun q => ∀ d ∈ q.1, (q.2+2+d).Prime)

def atomsOf (q : Finset ℕ × ℕ) : Finset ℕ := q.1.image (fun d => q.2+2+d)

theorem tuple_translation_injective {q q' : Finset ℕ × ℕ} (hz : 0 ∈ q.1) (hz' : 0 ∈ q'.1)
    (h : atomsOf q = atomsOf q') : q=q' := by
  have hmin : q.2+2 ∈ atomsOf q := by exact Finset.mem_image.mpr ⟨0,hz,by omega⟩
  have hmin' : q'.2+2 ∈ atomsOf q' := by exact Finset.mem_image.mpr ⟨0,hz',by omega⟩
  rw [h] at hmin
  rw [← h] at hmin'
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hmin
  obtain ⟨j,hj,he'⟩ := Finset.mem_image.mp hmin'
  have h2 : q.2=q'.2 := by omega
  apply Prod.ext _ h2
  ext d
  constructor
  · intro hd
    have hD : q.2+2+d ∈ atomsOf q := Finset.mem_image.mpr ⟨d,hd,rfl⟩
    rw [h] at hD
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hD
    rwa [show d=t by omega]
  · intro hd
    have hD : q'.2+2+d ∈ atomsOf q' := Finset.mem_image.mpr ⟨d,hd,rfl⟩
    rw [← h] at hD
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hD
    rwa [show d=t by omega]

theorem weighted_window_pairs (C a b : ℝ) (r n : ℕ) :
    weightedShapeWindow C a b r n = ∑ q ∈ anchorPairs C a b r n, tupleWeight q.1 (q.2+2) := by
  unfold weightedShapeWindow anchorPairs binHit
  simp only [Finset.sum_filter, Finset.sum_product]

theorem prime_count_sandwich (a b c C : ℝ) (ha : 0 < a) (hac : a ≤ c) (hcb : c < b)
    (hC : 2*b^2 ≤ C) (r : ℕ) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop,
      (anchoredPrimePairs C a c r n).card ≤ countMoment a b r n ∧
      countMoment a b r n ≤ (anchoredPrimePairs C a b r n).card := by
  have hb := ha.trans_le (hac.trans hcb.le)
  have hc := ha.trans_le hac
  have hn' : ∀ᶠ n : ℕ in atTop, b*xa n ≤ (n:ℝ) := by
    have ht := (logpow_negligible 1 1 (by norm_num)).const_mul b
    simp only [Real.rpow_one,mul_zero] at ht
    filter_upwards [ht.eventually_le_const (show (0:ℝ)<1 by norm_num),xa_eventually] with n h hn
    have hh : b*la n ≤ xa n := (div_le_iff₀ hn.2.1).1 (by simpa [mul_div_assoc] using h) |>.trans_eq (one_mul _)
    apply le_of_mul_le_mul_right _ (show 0 < la n by linarith [hn.1])
    calc
      b*xa n*la n = (b*la n)*xa n := by ring
      _ ≤ xa n*xa n := mul_le_mul_of_nonneg_right hh hn.2.1.le
      _ = n*la n := by rw [← pow_two,hn.2.2.1]
  have hd' : ∀ᶠ n : ℕ in atTop, 2*b^2*la n/xa n ≤ b-c := by
    have ht := (logpow_negligible 1 1 (by norm_num)).const_mul (2*b^2)
    simp only [Real.rpow_one,mul_zero] at ht
    filter_upwards [ht.eventually_le_const (sub_pos.mpr hcb)] with n hn
    simpa [mul_div_assoc] using hn
  filter_upwards [bin_width_uniform b hb,xa_eventually,anchorIndex_membership ha hac,
    anchorIndex_membership ha (hac.trans hcb.le),hn',hd'] with n hwidth hn hmC hmB hn' hd'
  rw [countMoment_as_subsets a b r n hr]
  constructor
  · apply Finset.card_le_card_of_injOn atomsOf ?_ ?_
    · intro q hq
      change q ∈ anchoredPrimePairs C a c r n at hq
      obtain ⟨h₁,hprime⟩ := Finset.mem_filter.mp hq
      obtain ⟨h₂,hbin⟩ := Finset.mem_filter.mp h₁
      obtain ⟨hD,hi⟩ := Finset.mem_product.mp h₂
      have hS : (atomsOf q).card=r := by
        rw [atomsOf, Finset.card_image_of_injective _ (by intro i j he; dsimp at he; omega)]
        exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD).1).2
      have hi' := (hmC q.2).1 hi
      have hlim : ((q.2+2:ℕ):ℝ) ≤ b*xa n := by
        have h₃ := (div_lt_iff₀ hn.2.1).1 hi'.2
        exact h₃.le.trans (mul_le_mul_of_nonneg_right hcb.le hn.2.1.le)
      have hwd : (diameter q.1:ℝ) ≤ 2*b^2*la n := hwidth _ _ (by omega) hlim hbin
      have hset (d : ℕ) (hd : d ∈ q.1) : q.2+2+d ∈ primeWindow a b n := by
        have hhi : (((q.2+2+d:ℕ):ℝ)/xa n) < b := by
          have he : (d:ℝ)/xa n ≤ b-c :=
            (div_le_div_of_nonneg_right (show (d:ℝ) ≤ diameter q.1 by exact_mod_cast (Finset.le_sup (f := id) hd)) hn.2.1.le).trans
              ((div_le_div_of_nonneg_right hwd hn.2.1.le).trans hd')
          push_cast at hi' ⊢
          rw [add_div]
          linarith only [hi'.2,he]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ?_),hprime d hd,?_,hhi⟩
        · exact_mod_cast ((div_lt_iff₀ hn.2.1).1 hhi).le.trans hn'
        · refine hi'.1.trans (div_le_div_of_nonneg_right ?_ hn.2.1.le)
          exact_mod_cast Nat.le_add_right (q.2+2) d
      change atomsOf q ∈ chosenPrimeSets a b r n
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,hS⟩, n/(q.2+2),Nat.div_le_self _ _,?_⟩
      · intro x hx
        obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
        exact hset d hd
      · intro x hx
        obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
        exact le_antisymm (Nat.div_le_div_left (by omega) (by omega))
          (hbin ▸ Nat.div_le_div_left (Nat.add_le_add_left (Finset.le_sup (f := id) hd) _) (by omega))
    · intro q hq q' hq' he
      exact tuple_translation_injective
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).2
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq').1).1).1).2 he
  · have hex : ∀ S ∈ chosenPrimeSets a b r n, ∃ q ∈ anchoredPrimePairs C a b r n, atomsOf q=S := by
      intro S hS
      obtain ⟨hsubcard,k,hk,hcomm⟩ := Finset.mem_filter.mp hS
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hsubcard
      have hnE : S.Nonempty := Finset.card_pos.mp (hcard ▸ hr)
      let m := S.min' hnE
      let D := S.image (fun p => p-m)
      have hm : m ∈ S := Finset.min'_mem _ _
      have hm0 := (Finset.mem_filter.mp (hsub hm)).2.1.two_le
      have hmm (p : ℕ) (hp : p ∈ S) : m ≤ p := Finset.min'_le _ _ hp
      have hzero : 0 ∈ D := Finset.mem_image.mpr ⟨m,hm,Nat.sub_self _⟩
      have hAtoms : atomsOf (D,m-2) = S := by
        ext p
        constructor
        · intro hp
          obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hp
          obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hd
          have hmq := hmm q hq
          exact (show q=p by change m-2+2+(q-m)=p at he; omega) ▸ hq
        · intro hp
          exact Finset.mem_image.mpr ⟨p-m,Finset.mem_image.mpr ⟨p,hp,rfl⟩,by dsimp; have := hmm p hp; omega⟩
      have hDcard : D.card=r := by
        have h := Finset.card_image_of_injective D (show Function.Injective (fun d : ℕ => m-2+2+d) by intro x y he; dsimp at he; omega)
        change (atomsOf (D,m-2)).card = D.card at h
        rwa [hAtoms,hcard,eq_comm] at h
      have h0 : b*xa n ≥ (m:ℝ) := ((div_lt_iff₀ hn.2.1).1 (Finset.mem_filter.mp (hsub hm)).2.2.2).le
      have hquot (d : ℕ) (hd : d ∈ D) : n/m = n/(m+d) := by
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
        rw [show m+(p-m)=p by have := hmm p hp; omega,hcomm _ hm,hcomm _ hp]
      have hdWidth (d : ℕ) (hd : d ∈ D) : d ≤ ⌈C*la n⌉₊ := by
        have hwd := hwidth m d (by omega) h0 (hquot d hd)
        apply (Nat.cast_le (α := ℝ)).mp
        have h1 : (d:ℝ) ≤ C*la n := hwd.trans (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hn.1))
        exact h1.trans (Nat.le_ceil _)
      have hDP : D ∈ anchoredPool (poolSize C n) r := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_powersetCard.mpr ⟨fun d hd => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hdWidth d hd)),hDcard⟩,hzero⟩
      have hmem : m-2 ∈ Finset.Ico (anchorIndex a n) (anchorIndex b n) := by
        apply (hmB _).2
        rw [Nat.sub_add_cancel hm0]
        exact (Finset.mem_filter.mp (hsub hm)).2.2
      have hdia : diameter D ∈ D := Finset.sup_mem (↑D) hzero
        (fun x hx y hy => by rcases le_total x y with hh|hh; simpa only [sup_eq_right.mpr hh] using hy; simpa only [sup_eq_left.mpr hh] using hx) D id (fun i hi => hi)
      refine ⟨(D,m-2),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hDP,hmem⟩,?_⟩,?_⟩,hAtoms⟩
      · dsimp
        rw [Nat.sub_add_cancel hm0]
        exact hquot _ hdia
      · intro d hd
        have hh : m-2+2+d ∈ atomsOf (D,m-2) := Finset.mem_image.mpr ⟨d,hd,rfl⟩
        rw [hAtoms] at hh
        exact (Finset.mem_filter.mp (hsub hh)).2.1
    have hh : chosenPrimeSets a b r n ⊆ (anchoredPrimePairs C a b r n).image atomsOf :=
      fun S hS => let ⟨q,hq,hqa⟩ := hex S hS; Finset.mem_image.mpr ⟨q,hq,hqa⟩
    exact (Finset.card_le_card hh).trans Finset.card_image_le

#print axioms prime_count_sandwich
#print axioms weighted_window_pairs
end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set Asymptotics
open scoped BigOperators Topology ArithmeticFunction.vonMangoldt
noncomputable section
open Classical

theorem log_xa_ratio : Tendsto (fun n : ℕ => Real.log (xa n)/la n) atTop (𝓝 (1/2:ℝ)) := by
  have hSmall := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp la_tends
  have ht : Tendsto (fun n : ℕ => (1+Real.log (la n)/la n)/2) atTop (𝓝 (1/2:ℝ)) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).add hSmall).div_const (2:ℝ)
  apply ht.congr'
  filter_upwards [xa_eventually,eventually_ge_atTop 3] with n hn hn3
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hL : 0 < la n := zero_lt_one.trans_le hn.1
  unfold xa
  rw [Real.sqrt_eq_rpow,Real.log_rpow (mul_pos hn0 hL),Real.log_mul hn0.ne' hL.ne']
  change _ = (1/2*(la n+Real.log (la n)))/la n
  field_simp

theorem tuple_atom_bounds (C a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hC : 0 < C) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ q ∈ anchorPairs C a b r n, ∀ d ∈ q.1,
      a*xa n ≤ ((q.2+2+d:ℕ):ℝ) ∧ ((q.2+2+d:ℕ):ℝ) ≤ (b+C+2)*xa n := by
  have hthin : ∀ᶠ n : ℕ in atTop, la n ≤ xa n := by
    have ht := logpow_negligible 1 1 (by norm_num)
    simp only [Real.rpow_one] at ht
    filter_upwards [ht.eventually_le_const (show (0:ℝ)<1 by norm_num),xa_eventually] with n h hn
    simpa using (div_le_iff₀ hn.2.1).1 h
  filter_upwards [xa_eventually,poolSize_bounds C hC,anchorIndex_membership ha hab,hthin] with n hn hp hm hthin
  intro q hq d hd
  obtain ⟨hD,hi⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
  obtain ⟨hl,hu⟩ := (hm q.2).1 hi
  have hD' := (hp.2 r q.1 hD).2.1 d hd
  push_cast at hl hu ⊢
  have hlo := (le_div_iff₀ hn.2.1).1 hl
  have hhi := (div_lt_iff₀ hn.2.1).1 hu
  have hsh := mul_le_mul_of_nonneg_left hthin (show 0 ≤ C+2 by linarith)
  exact ⟨by linarith only [hlo,Nat.cast_nonneg (α := ℝ) d], by linarith only [hhi,hD',hsh,show (b+C+2)*xa n=b*xa n+(C+2)*xa n by ring]⟩

theorem log_weight_uniform (C a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hC : 0 < C) (r : ℕ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ q ∈ anchorPairs C a b r n, ∀ d ∈ q.1,
      1/2-δ ≤ Real.log (q.2+2+d:ℕ)/la n ∧ Real.log (q.2+2+d:ℕ)/la n ≤ 1/2+δ := by
  have hExt (z : ℝ) (hz : 0 < z) : Tendsto (fun n : ℕ => Real.log (z*xa n)/la n) atTop (𝓝 (1/2:ℝ)) := by
    have h := log_xa_ratio.add ((tendsto_inv_atTop_zero.comp la_tends).const_mul (Real.log z))
    simp only [mul_zero,add_zero] at h
    apply h.congr'
    filter_upwards [xa_eventually] with n hn
    simp [Real.log_mul hz.ne' hn.2.1.ne',div_eq_mul_inv,add_mul,add_comm]
  have hB : 0 < b+C+2 := by linarith only [ha,hab,hC]
  filter_upwards [tuple_atom_bounds C a b ha hab hC r,xa_eventually,
    (hExt a ha).eventually_const_le (show (1/2:ℝ)-δ < 1/2 by linarith),
    (hExt (b+C+2) hB).eventually_le_const (show (1/2:ℝ)<1/2+δ by linarith)] with n hout hn hl hu
  intro q hq d hd
  obtain ⟨h₁,h₂⟩ := hout q hq d hd
  have hL := zero_le_one.trans hn.1
  have hp : (0:ℝ) < (q.2+2+d:ℕ) := (mul_pos ha hn.2.1).trans_le h₁
  exact ⟨hl.trans (div_le_div_of_nonneg_right (Real.log_le_log (mul_pos ha hn.2.1) h₁) hL),
    (div_le_div_of_nonneg_right (Real.log_le_log hp h₂) hL).trans hu⟩

#print axioms log_weight_uniform
end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set
open scoped BigOperators Topology ArithmeticFunction.vonMangoldt
noncomputable section
open Classical

def badPairs (C a b : ℝ) (r n Y : ℕ) : Finset (Finset ℕ × ℕ) :=
  (anchorPairs C a b r n).filter (fun q => ∃ d ∈ q.1, q.2+2+d ∈ nonprimePowers Y)

theorem badPairs_card (C a b : ℝ) (r n Y : ℕ) :
    (badPairs C a b r n Y).card ≤ (poolSize C n)^(r+1)*(nonprimePowers Y).card := by
  classical
  let Q := poolSize C n
  let s := badPairs C a b r n Y
  let t := (anchoredPool Q r) ×ˢ ((Finset.range Q) ×ˢ nonprimePowers Y)
  have someD (q : Finset ℕ × ℕ) (hq : q ∈ s) :
      ∃ d, d ∈ q.1 ∧ q.2+2+d ∈ nonprimePowers Y := (Finset.mem_filter.mp hq).2
  let f (q : Finset ℕ × ℕ) : Finset ℕ × ℕ × ℕ :=
    if hq : q ∈ s then (q.1, (someD q hq).choose, q.2+2+(someD q hq).choose) else (∅,0,0)
  have hMap : MapsTo f ↑s ↑t := by
    intro q hq
    change q ∈ s at hq
    have hD := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
    obtain ⟨hd,hpp⟩ := (someD q hq).choose_spec
    have hd' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD).1).1 hd
    change f q ∈ t
    rw [show f q = (q.1,(someD q hq).choose,q.2+2+(someD q hq).choose) by exact dif_pos hq]
    exact Finset.mem_product.mpr ⟨hD,Finset.mem_product.mpr ⟨hd',hpp⟩⟩
  have hInj : InjOn f ↑s := by
    intro q hq q' hq' h
    change q ∈ s at hq
    change q' ∈ s at hq'
    dsimp [f] at h
    rw [dif_pos hq,dif_pos hq'] at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun p => p.2.1) h
    have h₃ := congrArg (fun p => p.2.2) h
    dsimp at h₁ h₂ h₃
    exact Prod.ext h₁ (by omega)
  apply (Finset.card_le_card_of_injOn f hMap hInj).trans
  simp only [t,Finset.card_product,Finset.card_range,pow_succ,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (anchoredPool_card_bound Q r))

theorem pp_ambient_bound (C : ℝ) (hC : 0 < C) :
    ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ((nonprimePowers (ambient C n)).card:ℝ) ≤ K*Real.sqrt (xa n)*la n := by
  let A := Real.sqrt (C+11)+1
  let B := 2/Real.log 2+1
  have ha : 0 < A := by dsimp [A]; positivity
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < B := by dsimp [B]; positivity
  refine ⟨A*B,mul_pos ha hb,?_⟩
  filter_upwards [ambient_estimates C hC,xa_eventually,xa_tends.eventually_ge_atTop 1] with n hY hn hX
  let Y := ambient C n
  have hY0 : (0:ℝ)<Y := by exact_mod_cast (show 0<Y from by have := hY.2.2.2.2; omega)
  have hlg : Real.log Y ≤ 2*la n := (Real.log_le_log hY0 (by linarith only [hY0])).trans hY.2.2.2.1
  have hpow : (2:ℝ)^(Nat.log 2 Y) ≤ Y := by exact_mod_cast Nat.pow_log_le_self 2 (by exact_mod_cast hY0.ne')
  have hlogNat : (Nat.log 2 Y:ℝ) ≤ 2*la n/Real.log 2 := by
    have hh := Real.log_le_log (show (0:ℝ)<2^(Nat.log 2 Y) by positivity) hpow
    rw [Real.log_pow] at hh
    exact (le_div_iff₀ hl₂).2 (hh.trans hlg)
  have hlgb : (Nat.log 2 Y:ℝ)+1 ≤ B*la n := by
    dsimp [B]
    linarith only [hlogNat,hn.1,show (2/Real.log 2+1)*la n=2*la n/Real.log 2+la n by ring]
  have hs : (Y.sqrt:ℝ) ≤ Real.sqrt Y := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt hY0.le]
    exact_mod_cast Nat.sqrt_le' Y
  have hSQ : Real.sqrt Y ≤ Real.sqrt (C+11)*Real.sqrt (xa n) := by
    rw [← Real.sqrt_mul (show 0 ≤ C+11 by linarith)]
    exact Real.sqrt_le_sqrt hY.2.1
  have hSb : (Y.sqrt:ℝ)+1 ≤ A*Real.sqrt (xa n) := by
    have h1 : 1 ≤ Real.sqrt (xa n) := by simpa using Real.sqrt_le_sqrt hX
    dsimp [A]
    linarith only [hs,hSQ,h1,show (Real.sqrt (C+11)+1)*Real.sqrt (xa n)=
       Real.sqrt (C+11)*Real.sqrt (xa n)+Real.sqrt (xa n) by ring]
  calc
    _ ≤ ((Y.sqrt:ℝ)+1)*((Nat.log 2 Y:ℝ)+1) := by exact_mod_cast nonprimePowers_card Y
    _ ≤ _ := (mul_le_mul hSb hlgb (by positivity) (by positivity)).trans_eq (by ring)

#print axioms badPairs_card
#print axioms pp_ambient_bound
end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set
open scoped BigOperators Topology ArithmeticFunction.vonMangoldt
noncomputable section
open Classical

def primePairWeight (C a b : ℝ) (r n : ℕ) : ℝ :=
  ∑ q ∈ anchoredPrimePairs C a b r n, tupleWeight q.1 (q.2+2)

def primePowerError (C a b : ℝ) (r n : ℕ) : ℝ :=
  ((badPairs C a b r n (ambient (b+C+2) n)).card:ℝ)*(2*la n)^r

theorem prime_only_difference (C a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hC : 0 < C) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      0 ≤ weightedShapeWindow C a b r n-primePairWeight C a b r n ∧
      weightedShapeWindow C a b r n-primePairWeight C a b r n ≤ primePowerError C a b r n := by
  have hB : 0 < b+C+2 := by linarith only [ha,hab,hC]
  filter_upwards [tuple_atom_bounds C a b ha hab hC r,xa_eventually,ambient_estimates (b+C+2) hB] with n hp hn hY
  let s := anchorPairs C a b r n
  let t := anchoredPrimePairs C a b r n
  let f := fun q : Finset ℕ × ℕ => tupleWeight q.1 (q.2+2)
  let Y := ambient (b+C+2) n
  let bad := badPairs C a b r n Y
  have hts : t ⊆ s := Finset.filter_subset _ _
  have hSub : bad ⊆ s\t := by
    intro q hq
    obtain ⟨hs,d,hd,hbad⟩ := Finset.mem_filter.mp hq
    apply Finset.mem_sdiff.mpr
    exact ⟨hs,fun ht => (Finset.mem_filter.mp hbad).2.2 ((Finset.mem_filter.mp ht).2 d hd)⟩
  have hf (q : Finset ℕ × ℕ) : 0 ≤ f q :=
    Finset.prod_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hYlim (q : Finset ℕ × ℕ) (hq : q ∈ s) (d : ℕ) (hd : d ∈ q.1) : q.2+2+d ≤ Y := by
    have hh := (hp q hq d hd).2
    have hceil : (b+C+2+10)*xa n ≤ (Y:ℝ) := Nat.le_ceil _
    have hle := hh.trans ((mul_le_mul_of_nonneg_right (show b+C+2 ≤ b+C+2+10 by linarith) hn.2.1.le).trans hceil)
    exact_mod_cast hle
  have hY0 : (0:ℝ) < Y := by exact_mod_cast (show 0 < Y from by have := hY.2.2.2.2; omega)
  have hlogY := (Real.log_le_log hY0 (by linarith only [hY0])).trans hY.2.2.2.1
  have hcap (q : Finset ℕ × ℕ) (hq : q ∈ s) : f q ≤ (2*la n)^r := by
    have hD := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
    have hcr := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD).1).2
    rw [← hcr,← Finset.prod_const]
    change (∏ d ∈ q.1, Λ (q.2+2+d)) ≤ _
    apply Finset.prod_le_prod (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro d hd
    have hd0 : (0:ℝ) < (q.2+2+d:ℕ) := by exact_mod_cast (show 0<q.2+2+d by omega)
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      ((Real.log_le_log hd0 (by exact_mod_cast hYlim q hq d hd)).trans hlogY)
  rw [weighted_window_pairs]
  change 0 ≤ (∑ q ∈ s, f q)-(∑ q ∈ t, f q) ∧
    (∑ q ∈ s, f q)-(∑ q ∈ t, f q) ≤ (bad.card:ℝ)*(2*la n)^r
  have he := Finset.sum_sdiff (f := f) hts
  have hsplit : (∑ q ∈ s, f q)-(∑ q ∈ t, f q) = ∑ q ∈ s\t, f q := by linarith only [he]
  rw [hsplit]
  refine ⟨Finset.sum_nonneg (fun q _ => hf q),?_⟩
  have hzero (q : Finset ℕ × ℕ) (hq : q ∈ s\t) (hnb : q ∉ bad) : f q=0 := by
    obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hq
    have hnp : ¬ (∀ d ∈ q.1, (q.2+2+d).Prime) := fun H => ht (Finset.mem_filter.mpr ⟨hs,H⟩)
    push_neg at hnp
    obtain ⟨d,hd,hnp⟩ := hnp
    have hnpp : ¬ IsPrimePow (q.2+2+d) := by
      intro h
      exact hnb (Finset.mem_filter.mpr ⟨hs,d,hd,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hYlim q hs d hd)),h,hnp⟩⟩)
    exact Finset.prod_eq_zero hd (not_ne_iff.mp (fun h => hnpp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h)))
  have hre : ∑ q ∈ s\t, f q = ∑ q ∈ bad, f q := by
    symm
    exact Finset.sum_subset hSub hzero
  rw [hre,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum (fun q hq => hcap q (Finset.mem_filter.mp hq).1)

theorem primePowerError_negligible (C a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hC : 0 < C) (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => primePowerError C a b r n/normMomentScale r n) atTop (𝓝 0) := by
  have hB : 0 < b+C+2 := by linarith only [ha,hab,hC]
  obtain ⟨K,hK,hk⟩ := pp_ambient_bound (b+C+2) hB
  let A := (C+2)^(r+1)*K*2^r
  have hT := (logpow_negligible ((r+3:ℕ):ℝ) (1/2) (by norm_num)).const_mul A
  simp only [Real.rpow_natCast,← Real.sqrt_eq_rpow,mul_zero] at hT
  apply squeeze_zero' _ _ hT
  · filter_upwards [xa_eventually] with n h
    have hL := zero_lt_one.trans_le h.1
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (by unfold normMomentScale; exact (mul_pos h.2.1 (pow_pos hL _)).le)
  · filter_upwards [xa_eventually,poolSize_bounds C hC,hk] with n hn hpool hk
    let X := xa n
    let L := la n
    have hx : 0 < X := hn.2.1
    have hl : 0 < L := zero_lt_one.trans_le hn.1
    have hp : ((badPairs C a b r n (ambient (b+C+2) n)).card:ℝ) ≤
        ((C+2)*L)^(r+1)*(K*Real.sqrt X*L) := by
      have hh := badPairs_card C a b r n (ambient (b+C+2) n)
      exact (show ((badPairs C a b r n (ambient (b+C+2) n)).card:ℝ) ≤
        (poolSize C n:ℝ)^(r+1)*((nonprimePowers (ambient (b+C+2) n)).card:ℝ) by exact_mod_cast hh).trans
        (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hpool.1 _) hk (Nat.cast_nonneg _) (by positivity))
    change _ ≤ A*(L^(r+3)/Real.sqrt X)
    calc
      _ ≤ (((C+2)*L)^(r+1)*(K*Real.sqrt X*L)*(2*L)^r)/(X*L^(r-1)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
      _ = _ := by
        let S := Real.sqrt X
        have hs : 0 < S := Real.sqrt_pos.mpr hx
        have hX : X = S^2 := (Real.sq_sqrt hx.le).symm
        have hL : L^r = L^(r-1)*L := by rw [← pow_succ,Nat.sub_add_cancel hr]
        have hLL : L^(r+3)=L^(r+1)*L*L := by simp [show r+3=(r+1)+1+1 by omega,pow_succ]
        change (((C+2)*L)^(r+1)*(K*S*L)*(2*L)^r)/(X*L^(r-1)) = ((C+2)^(r+1)*K*2^r)*(L^(r+3)/S)
        rw [hX,mul_pow,mul_pow,hL,hLL]
        field_simp
        <;> ring

#print axioms prime_only_difference
#print axioms primePowerError_negligible
end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set
open scoped BigOperators Topology ArithmeticFunction.vonMangoldt
noncomputable section
open Classical

theorem primePair_weight_bounds (C a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hC : 0 < C) (r : ℕ)
    (hr : 0 < r) (δ : ℝ) (hδ : 0 < δ) (hd : δ < 1/2) :
    ∀ᶠ n : ℕ in atTop, let Q := ((anchoredPrimePairs C a b r n).card:ℝ)/(xa n/la n)
      let W := primePairWeight C a b r n/normMomentScale r n
      W/(1/2+δ)^r ≤ Q ∧ Q ≤ W/(1/2-δ)^r := by
  filter_upwards [log_weight_uniform C a b ha hab hC r δ hδ,xa_eventually] with n hlog hn
  let X := xa n
  let L := la n
  let s := anchoredPrimePairs C a b r n
  have hX : 0 < X := hn.2.1
  have hL : 0 < L := zero_lt_one.trans_le hn.1
  have hp : 0 < (1/2:ℝ)-δ := sub_pos.mpr hd
  have hq : 0 < (1/2:ℝ)+δ := by positivity
  have hlocal (q : Finset ℕ × ℕ) (hq : q ∈ s) :
      ((1/2-δ)*L)^r ≤ tupleWeight q.1 (q.2+2) ∧ tupleWeight q.1 (q.2+2) ≤ ((1/2+δ)*L)^r := by
    obtain ⟨hS,hprime⟩ := Finset.mem_filter.mp hq
    have hD := (Finset.mem_product.mp (Finset.mem_filter.mp hS).1).1
    have hcr := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD).1).2
    rw [← hcr,← Finset.prod_const,← Finset.prod_const]
    unfold tupleWeight
    constructor
    · apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro d hd
      rw [ArithmeticFunction.vonMangoldt_apply_prime (hprime d hd)]
      exact (le_div_iff₀ hL).1 (hlog q hS d hd).1
    · apply Finset.prod_le_prod (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      intro d hd
      rw [ArithmeticFunction.vonMangoldt_apply_prime (hprime d hd)]
      exact (div_le_iff₀ hL).1 (hlog q hS d hd).2
  have hh₁ := Finset.sum_le_sum (fun q hq => (hlocal q hq).1)
  have hh₂ := Finset.sum_le_sum (fun q hq => (hlocal q hq).2)
  simp only [Finset.sum_const,nsmul_eq_mul] at hh₁ hh₂
  have H (x : ℝ) (hx : 0 < x) : (s.card:ℝ)* (x*L)^r/(X*L^(r-1))/ x^r = (s.card:ℝ)/(X/L) := by
    rw [mul_pow,show L^r=L^(r-1)*L by rw [← pow_succ,Nat.sub_add_cancel hr]]
    field_simp
    <;> ring
  change (∑ q ∈ s, tupleWeight q.1 (q.2+2))/(X*L^(r-1))/(1/2+δ)^r ≤ (s.card:ℝ)/(X/L) ∧
    (s.card:ℝ)/(X/L) ≤ (∑ q ∈ s, tupleWeight q.1 (q.2+2))/(X*L^(r-1))/(1/2-δ)^r
  constructor
  · rw [← H (1/2+δ) hq]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh₂ (by positivity)) (by positivity)
  · rw [← H (1/2-δ) hp]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh₁ (by positivity)) (by positivity)

theorem prime_window_limit
    (HL : CompactHL) (ME : MertensUpper) (VD : WeylVdCInput) (KL : FirstDerivativeSum)
    (ET : WeightedErdosTuran) (GM : GallagherMean) (r : ℕ) (hr : 0 < r)
    (a b C : ℝ) (ha : 0 < a) (hab : a ≤ b) (hC : 0 < C) (hCb : b^2 ≤ C) :
    Tendsto (fun n : ℕ => ((anchoredPrimePairs C a b r n).card:ℝ)/(xa n/la n))
      atTop (𝓝 (2^r*(profilePrimitive r b-profilePrimitive r a))) := by
  let v := profilePrimitive r b-profilePrimitive r a
  have hW := weighted_window_limit HL ME VD KL ET GM r hr a b C ha hab hC hCb
  have hE := primePowerError_negligible C a b ha hab hC r hr
  have hD : Tendsto (fun n : ℕ => (weightedShapeWindow C a b r n-primePairWeight C a b r n)/normMomentScale r n)
      atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hE
    · filter_upwards [prime_only_difference C a b ha hab hC r,xa_eventually] with n h hn
      have hl : 0 < la n := zero_lt_one.trans_le hn.1
      exact div_nonneg h.1 (show 0 ≤ normMomentScale r n from (mul_pos hn.2.1 (pow_pos hl _)).le)
    · filter_upwards [prime_only_difference C a b ha hab hC r,xa_eventually] with n h hn
      have hl : 0 < la n := zero_lt_one.trans_le hn.1
      exact div_le_div_of_nonneg_right h.2 (show 0 ≤ normMomentScale r n from (mul_pos hn.2.1 (pow_pos hl _)).le)
  have hP : Tendsto (fun n : ℕ => primePairWeight C a b r n/normMomentScale r n) atTop (𝓝 v) := by
    convert hW.sub hD using 1
    · funext n
      ring
    · simp [v]
  have hEq : v/(1/2:ℝ)^r = 2^r*v := by rw [one_div,inv_pow,div_inv_eq_mul,mul_comm]
  let d := fun j : ℕ => 1/((j:ℝ)+3)
  have hd : Tendsto d atTop (𝓝 0) := by
    have H : Tendsto (fun j : ℕ => (j:ℝ)+3) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
    simpa [d,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp H
  have hdp (j : ℕ) : 0 < d j := by dsimp [d]; positivity
  have hds (j : ℕ) : d j < 1/2 := by
    dsimp only [d]
    apply (div_lt_iff₀ (show 0<(j:ℝ)+3 by positivity)).2
    nlinarith only [Nat.cast_nonneg (α := ℝ) j]
  have htL : Tendsto (fun j => v/(1/2+d j)^r) atTop (𝓝 (2^r*v)) := by
    rw [← hEq]
    simpa only [add_zero,Pi.div_def] using
      (tendsto_const_nhds (x := v)).div ((tendsto_const_nhds (x := (1/2:ℝ))).add hd |>.pow r)
        (pow_ne_zero _ (by norm_num))
  have htR : Tendsto (fun j => v/(1/2-d j)^r) atTop (𝓝 (2^r*v)) := by
    rw [← hEq]
    simpa only [sub_zero,Pi.div_def] using
      (tendsto_const_nhds (x := v)).div ((tendsto_const_nhds (x := (1/2:ℝ))).sub hd |>.pow r)
        (pow_ne_zero _ (by norm_num))
  rw [tendsto_order]
  constructor
  · intro z hz
    obtain ⟨j,hj⟩ := (tendsto_const_nhds.eventually_lt htL hz).exists
    have ht := hP.div_const ((1/2+d j)^r)
    filter_upwards [tendsto_const_nhds.eventually_lt ht hj,primePair_weight_bounds C a b ha hab hC r hr (d j) (hdp j) (hds j)] with n hz hn
    exact hz.trans_le hn.1
  · intro z hz
    obtain ⟨j,hj⟩ := (htR.eventually_lt tendsto_const_nhds hz).exists
    have ht := hP.div_const ((1/2-d j)^r)
    filter_upwards [ht.eventually_lt tendsto_const_nhds hj,primePair_weight_bounds C a b ha hab hC r hr (d j) (hdp j) (hds j)] with n hz hn
    exact hn.2.trans_lt hz

#print axioms prime_window_limit
end
end OSP.Erdos912

namespace OSP.Erdos912
open Filter Set
open scoped BigOperators Topology ArithmeticFunction.vonMangoldt
noncomputable section

theorem prime_bin_moment_limit
    (HL : CompactHL) (ME : MertensUpper) (VD : WeylVdCInput) (KL : FirstDerivativeSum)
    (ET : WeightedErdosTuran) (GM : GallagherMean) (r : ℕ) (hr : 0 < r)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    Tendsto (fun n : ℕ => (countMoment a b r n:ℝ)/(xa n/la n))
      atTop (𝓝 (2^r*(profilePrimitive r b-profilePrimitive r a))) := by
  let C := 2*b^2+1
  have hb : 0 < b := ha.trans hab
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : b^2 ≤ C := by dsimp [C]; nlinarith only [sq_nonneg b]
  have hx (t : ℝ) (hat : a ≤ t) (ht : t ≤ b) :=
    prime_window_limit HL ME VD KL ET GM r hr a t C ha hat hC ((pow_le_pow_left₀ (ha.le.trans hat) ht 2).trans hB)
  let c := fun j : ℕ => b-(b-a)/((j:ℝ)+1)
  have hc (j : ℕ) : a ≤ c j ∧ c j < b := by
    have hj : (1:ℝ) ≤ (j:ℝ)+1 := by linarith only [Nat.cast_nonneg (α := ℝ) j]
    have hj0 := zero_lt_one.trans_le hj
    exact ⟨by dsimp only [c]; linarith only [div_le_self (sub_nonneg.mpr hab.le) hj],
      sub_lt_self _ (div_pos (sub_pos.mpr hab) hj0)⟩
  have hct : Tendsto c atTop (𝓝 b) := by
    have hi : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
    have hh := (tendsto_inv_atTop_zero.comp hi).const_mul (b-a)
    simpa [c,Function.comp_def,div_eq_mul_inv] using (tendsto_const_nhds (x := b)).sub hh
  have hp : Continuous (profilePrimitive r) := by unfold profilePrimitive; fun_prop
  let M := fun z => 2^r*(profilePrimitive r z-profilePrimitive r a)
  have hMt : Tendsto (fun j => M (c j)) atTop (𝓝 (M b)) := by
    exact ((continuous_const.mul (hp.sub continuous_const)).continuousAt.tendsto).comp hct
  rw [tendsto_order]
  constructor
  · intro z hz
    obtain ⟨j,hj⟩ := (tendsto_const_nhds.eventually_lt hMt hz).exists
    have hS := prime_count_sandwich a b (c j) C ha (hc j).1 (hc j).2 (by dsimp [C]; linarith) r hr
    filter_upwards [tendsto_const_nhds.eventually_lt (hx _ (hc j).1 (hc j).2.le) hj,hS,xa_eventually] with n hz hs hn
    exact hz.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hs.1)
      (div_nonneg hn.2.1.le (zero_le_one.trans hn.1)))
  · intro z hz
    have hS := prime_count_sandwich a b a C ha le_rfl hab (by dsimp [C]; linarith) r hr
    filter_upwards [(hx b hab.le le_rfl).eventually_lt tendsto_const_nhds hz,hS,xa_eventually] with n hz hs hn
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hs.2)
      (div_nonneg hn.2.1.le (zero_le_one.trans hn.1))).trans_lt hz

#print axioms prime_bin_moment_limit
end
end OSP.Erdos912
