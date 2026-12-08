import WeightedSidonLocalTilt
open Finset BigOperators
namespace OSP.WeightedSidon

noncomputable def bandLength (l b : ℤ) : ℕ := (Icc l b).card
lemma bandLength_le {n : ℕ} {l b : ℤ} (hl : 1≤l) (hb : b≤n) : bandLength l b≤n := by
  have hs : Icc l b ⊆ Icc (1:ℤ) (n:ℤ) := by
    intro x hx
    exact mem_Icc.mpr ⟨hl.trans (mem_Icc.mp hx).1,(mem_Icc.mp hx).2.trans hb⟩
  have hv : (Icc (1:ℤ) (n:ℤ)).card=n := by rw [Int.card_Icc]; omega
  exact (card_le_card hs).trans_eq hv

lemma affine_band_norm (n u : ℕ) (A H : ℝ) (l b : ℤ)
    (hl : 1≤l) (hb : b≤n) :
    (∑ y∈Icc (1-(u:ℤ)) (n:ℤ), (A+H*band l b y)^2) =
      ((n:ℝ)+u)*A^2+(bandLength l b:ℝ)*(2*A*H+H^2) := by
  classical
  let S := Icc (1-(u:ℤ)) (n:ℤ)
  let J := Icc l b
  have hSub : J⊆S := by
    intro x hx
    have h := mem_Icc.mp hx
    exact mem_Icc.mpr ⟨by omega,h.2.trans hb⟩
  have hx (x : ℤ) : (A+H*band l b x)^2 =
      A^2+(if x∈J then 2*A*H+H^2 else 0) := by
    by_cases hh : x∈J
    · rw [if_pos hh,show band l b x=1 from if_pos (mem_Icc.mp hh)]
      ring
    · rw [if_neg hh,show band l b x=0 from if_neg (fun h => hh (mem_Icc.mpr h))]
      ring
  simp_rw [hx]
  change (∑ y∈S, (A^2+(if y∈J then 2*A*H+H^2 else 0)))=_
  rw [sum_add_distrib,←sum_filter]
  have hF : (S.filter fun x => x∈J)=J := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨hSub h,h⟩⟩
  rw [hF,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hc : S.card=n+u := by dsimp [S]; rw [Int.card_Icc]; omega
  rw [hc,Nat.cast_add]
  rfl

noncomputable def spatialRate (C T h θ : ℝ) : ℝ :=
  (1+θ)*(h^2+(θ*(C+1)^2+h^2*T^2)/C) +
    θ*(C+T) + |h| * T * Real.sqrt (6*θ)*(1+θ)

lemma normalized_spatial_part_bound {n u : ℕ} (hn : 0<n) (hu : 0<u)
    (S : RecordScheme n) (r : S.records) (c C T h θ : ℝ)
    (hC : 0<C) (hT : 0≤T) (hh : |h|≤1) (hhT : |h| * T≤C/2)
    (hθ : 0≤θ) (huθ : (u:ℝ)≤θ*n)
    (hnθ : 1≤θ*n)
    (hwin : windowSquare n u (recordPhi S r)≤1+θ)
    (l b : ℤ) (hl : 1≤l) (hb : b≤n)
    (hp : ∀ P∈S.parts r, Real.log (1+∑ x∈P,siteTilt c h l b x) ≤
      (C+h^2)*Real.sqrt P.card + (h*T)*((countBand (band l b) P:ℝ)/Real.sqrt P.card)) :
    (∑ P∈S.parts r, Real.log (1+∑ x∈P,siteTilt c h l b x)) ≤
      Real.sqrt n * (C + (h*T)*(bandLength l b:ℝ)/n + spatialRate C T h θ) := by
  classical
  let f := recordPhi S r
  let A := C+h^2
  let H := h*T
  let τ := (bandLength l b:ℝ)/n
  let B := (θ*(C+1)^2+h^2*T^2)/C
  let Q := A+H*τ
  let N := Real.sqrt (n:ℝ)
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hN : 0<N := Real.sqrt_pos.2 hn0
  have hN2 : N^2=n := Real.sq_sqrt hn0.le
  have hτ0 : 0≤τ := by dsimp [τ]; positivity
  have hτ1 : τ≤1 := (div_le_one hn0).mpr (by exact_mod_cast bandLength_le hl hb)
  have hτEq : τ*(n:ℝ)=bandLength l b := by dsimp [τ]; field_simp
  have hHlo : -(C/2)≤H := by
    have h := mul_le_mul_of_nonneg_right (neg_abs_le h) hT
    dsimp [H]
    linarith
  have hHup : H≤T := by
    apply mul_le_of_le_one_left hT
    exact (le_abs_self h).trans hh
  have hAlo : 0<A := by dsimp [A]; positivity
  have hh2 : h^2≤1 := by
    have h := pow_le_pow_left₀ (abs_nonneg h) hh 2
    simpa only [one_pow,sq_abs] using h
  have hAup : A≤C+1 := by dsimp [A]; linarith
  have hQlo : C/2≤Q := by
    have hL := mul_le_mul_of_nonneg_right hHlo hτ0
    dsimp [Q,A]
    nlinarith [mul_le_mul_of_nonneg_left hτ1 hC.le, sq_nonneg h]
  have hQup : Q≤C+h^2+T := by
    have h1 := mul_le_mul_of_nonneg_right hHup hτ0
    have h2 := mul_le_mul_of_nonneg_left hτ1 hT
    dsimp [Q,A]
    linarith
  have hB : 0≤B := by dsimp [B]; positivity
  let D := ∑ y∈Icc (1-(u:ℤ)) (n:ℤ), (A+H*band l b y)^2
  have hD :
      D ≤ ((n:ℝ))*(Q^2+C*B) := by
    dsimp [D]
    rw [affine_band_norm n u A H l b hl hb,←hτEq]
    have h1 := mul_le_mul_of_nonneg_right huθ (sq_nonneg A)
    have h2 := pow_le_pow_left₀ hAlo.le hAup 2
    have h3 := mul_le_mul_of_nonneg_left h2 hθ
    have h3' := mul_le_mul_of_nonneg_left h3 hn0.le
    have h4 := mul_le_mul_of_nonneg_left hτ1 (sq_nonneg H)
    have h4' := mul_le_mul_of_nonneg_left h4 hn0.le
    have heq : C*B=θ*(C+1)^2+h^2*T^2 := by dsimp [B]; field_simp
    rw [heq]
    dsimp [Q,H] at *
    nlinarith only [h1,h3',h4',mul_nonneg hn0.le (sq_nonneg (h*T*τ))]
  have hD2 : D≤(N*(Q+B))^2 := by
    have hb2 : C*B≤ 2*Q*B+B^2 := by nlinarith [mul_nonneg (show 0≤2*Q-C by linarith) hB]
    rw [mul_pow,hN2]
    exact hD.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hb2]) hn0.le)
  have hDs : Real.sqrt D≤N*(Q+B) := Real.sqrt_le_iff.mpr ⟨mul_nonneg hN.le (by linarith), hD2⟩
  have hw1 : Real.sqrt (windowSquare n u f)≤1+θ :=
    (Real.sqrt_le_sqrt hwin).trans
      (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith [sq_nonneg θ]⟩)
  have hBur : Real.sqrt (4*(u:ℝ)+2) ≤ N*Real.sqrt (6*θ) := by
    have h : 4*(u:ℝ)+2≤(n:ℝ)*(6*θ) := by nlinarith only [huθ,hnθ]
    rw [←Real.sqrt_mul hn0.le]
    exact Real.sqrt_le_sqrt h
  have hz := smoothed_part_bound hu S r c h A T hT l b hp
  have hF := mul_le_mul hw1 hDs (Real.sqrt_nonneg _) (by linarith : 0≤1+θ)
  have hG := mul_le_mul hBur hw1 (Real.sqrt_nonneg _) (show 0≤N*Real.sqrt (6*θ) by positivity)
  have hGt := mul_le_mul_of_nonneg_left hG (mul_nonneg (abs_nonneg h) hT)
  have hpos : 0≤θ*(C+T-(C+H*τ)) := by
    apply mul_nonneg hθ
    have h := mul_le_mul_of_nonneg_right hHup hτ0
    have h' := mul_le_mul_of_nonneg_left hτ1 hT
    linarith
  have hEnd : (1+θ)*(Q+B) + |h| * T*Real.sqrt (6*θ)*(1+θ) ≤
      C+H*τ+spatialRate C T h θ := by
    unfold spatialRate
    dsimp [Q,A,B] at *
    nlinarith only [hpos]
  have hOut := mul_le_mul_of_nonneg_left hEnd hN.le
  rw [show (h*T)*(bandLength l b:ℝ)/n=H*τ by dsimp [H,τ]; ring]
  change _≤N*(C+H*τ+spatialRate C T h θ)
  exact hz.trans ((add_le_add hF hGt).trans (by
    calc
      _ = N*((1+θ)*(Q+B)+|h| * T*Real.sqrt (6*θ)*(1+θ)) := by ring
      _ ≤ _ := hOut))

#print axioms normalized_spatial_part_bound

def YangSpatialInput : Prop :=
  ∀ delta : ℝ, 0<delta → ∃ N : ℕ, ∀ n≥N, ∃ S : RecordScheme n,
    (S.records.card:ℝ)≤Real.exp (delta*Real.sqrt n) ∧
    (∀ r, ((S.removed r).card:ℝ)≤delta*Real.sqrt n) ∧
    (∀ r, partMass S r≤(1+delta)*Real.sqrt n) ∧
    (∀ r, windowExcess n n (recordPhi S r)≤delta*n)

lemma spatial_yang_hom (h : YangSpatialInput) : YangHomogeneousInput := by
  intro delta hd
  obtain ⟨N,hN⟩ := h delta hd
  exact ⟨N,fun n hn => by obtain ⟨S,h1,h2,h3,_⟩ := hN n hn; exact ⟨S,h1,h2,h3⟩⟩

theorem eventual_tilt_pressure_upper (Y : YangSpatialInput) {a : ℕ} {c C : ℝ}
    (hc : 0<c) (hmax : WidthMaximum c C a)
    (hun : ∀ b : ℕ, 0<b → b≠a → widthScore b c<C) :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ h : ℝ, |h|≤h₀ → ∀ eps : ℝ, 0<eps →
      ∃ N : ℕ, ∀ n≥N, ∀ l b : ℤ, 1≤l → b≤n →
      Real.log (partition n (siteTilt c h l b))/Real.sqrt n ≤
        C + (h*typicalCoeff c a)*(bandLength l b:ℝ)/n +
            h^2*(1+(typicalCoeff c a)^2/C)+eps := by
  classical
  obtain ⟨h₁,h10,hP⟩ := unique_width_part_envelope hc hmax hun
  let T := typicalCoeff c a
  have hT : 0≤T := by dsimp [T,typicalCoeff]; positivity
  have hCp : 0<C := by
    rw [hmax.2.1,widthScore]
    have ha : (0:ℝ)<a := by exact_mod_cast hmax.1
    exact div_pos (Real.log_pos (by have q := mul_pos ha hc; linarith)) (by positivity)
  let h₀ := min h₁ (min 1 (C/(2*(T+1))))
  have hp : 0<h₀ := lt_min h10 (lt_min zero_lt_one (by positivity))
  refine ⟨h₀,hp,?_⟩
  intro h hh eps he
  have hh1 : |h|≤h₁ := hh.trans (min_le_left ..)
  have hh2 : |h|≤1 := (hh.trans (min_le_right ..)).trans (min_le_left ..)
  have hhT : |h| * T≤C/2 := by
    have hx := (hh.trans (min_le_right ..)).trans (min_le_right (1:ℝ) (C/(2*(T+1))))
    have hh0 := (le_div_iff₀ (show 0<2*(T+1) by positivity)).mp hx
    nlinarith only [hh0,abs_nonneg h]
  let W := max 1 c *Real.exp |h|
  have hW1 : 1≤W := by
    have hx : 1≤Real.exp |h| := by simpa using Real.exp_le_exp.mpr (abs_nonneg h)
    exact (one_mul (1:ℝ)).ge.trans (mul_le_mul (le_max_left ..) hx zero_le_one
      (by positivity : 0≤max (1:ℝ) c))
  let F (θ : ℝ) := spatialRate C T h θ + (θ^2/16)*(1+Real.log W)
  have hF : Continuous F := by
    unfold F spatialRate
    fun_prop
  have hF0 : F 0=h^2*(1+T^2/C) := by
    norm_num [F,spatialRate]
    ring
  obtain ⟨ζ,hζ,hζb⟩ := Metric.continuousAt_iff.mp hF.continuousAt eps he
  let θ := min (ζ/2) 1
  have hθ : 0<θ := lt_min (by linarith) zero_lt_one
  have hθ1 : θ≤1 := min_le_right .. 
  have hdist : dist θ (0:ℝ)<ζ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hθ]
    exact (min_le_left ..).trans_lt (by linarith)
  have hFt := hζb hdist
  rw [Real.dist_eq,hF0] at hFt
  have hFup : F θ≤h^2*(1+T^2/C)+eps := by
    have hx := le_abs_self (F θ-h^2*(1+T^2/C))
    linarith
  let δ := θ^2/16
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨N₁,hN₁⟩ := Y δ hδ
  let X := 4*(1+δ)/θ^2
  have hX : 0<X := by positivity
  obtain ⟨N₂,hN₂⟩ := exists_nat_gt (max (2/θ) (X^2))
  refine ⟨max 1 (max N₁ N₂),?_⟩
  intro n hn l b hl hb
  have hn0 : 0<n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)
  have hnR : (0:ℝ)<n := by exact_mod_cast hn0
  have hn2 : (N₂:ℝ)≤n := by exact_mod_cast ((le_max_right N₁ N₂).trans ((le_max_right 1 _).trans hn))
  have hnSize : 2≤θ*(n:ℝ) := by
    have h := (le_max_left (2/θ) (X^2)).trans (hN₂.le.trans hn2)
    rw [div_le_iff₀ hθ] at h
    simpa [mul_comm] using h
  have hSQ : X≤Real.sqrt (n:ℝ) := by
    have h := (le_max_right (2/θ) (X^2)).trans (hN₂.le.trans hn2)
    have hsn := Real.sq_sqrt hnR.le
    have hsn' := Real.sqrt_nonneg (n:ℝ)
    nlinarith
  let u : ℕ := ⌈θ*(n:ℝ)/2⌉₊
  have huL : θ*(n:ℝ)/2≤u := Nat.le_ceil _
  have huU : (u:ℝ)<θ*(n:ℝ)/2+1 := Nat.ceil_lt_add_one (by positivity)
  have huθ : (u:ℝ)≤θ*n := by linarith
  have hu0 : 0<u := by exact_mod_cast (show (0:ℝ)<u by linarith)
  have huR : (0:ℝ)<u := by exact_mod_cast hu0
  have hun : u≤n := by
    have hh := mul_le_mul_of_nonneg_right hθ1 hnR.le
    norm_num at hh
    exact_mod_cast huθ.trans hh
  obtain ⟨S,hCount,hRemoved,hMass,hCorr⟩ := hN₁ n ((le_max_left N₁ N₂).trans ((le_max_right 1 _).trans hn))
  have hWin (r : S.records) : windowSquare n u (recordPhi S r)≤1+θ := by
    have hW := window_square_bound n u hu0 (recordPhi S r) (recordPhi_supp S r)
    have hCorr' : windowExcess n u (recordPhi S r) ≤ δ*(n:ℝ) := by
      apply le_trans _ (hCorr r)
      unfold windowExcess
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => le_max_left _ _)
      intro d hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans (by exact_mod_cast hun)⟩
    have hC0 := (recordPhi_corr0 S r).trans (hMass r)
    have hsq := Real.sq_sqrt hnR.le
    have hsn := Real.sqrt_nonneg (n:ℝ)
    have hsf : (1+δ)*Real.sqrt n≤(θ/2)*(u:ℝ) := by
      have h := (div_le_iff₀ (sq_pos_of_pos hθ)).mp hSQ
      have h' := mul_le_mul_of_nonneg_right h hsn
      nlinarith only [h',hsq,
        mul_le_mul_of_nonneg_left huL (show 0≤θ/2 by positivity)]
    have hsc : 2*(δ*(n:ℝ))≤(θ/4)*(u:ℝ) := by
      dsimp [δ]
      nlinarith only [mul_le_mul_of_nonneg_left huL (show 0≤θ/4 by positivity)]
    apply hW.trans
    rw [div_le_iff₀ huR]
    nlinarith only [hCorr',hC0,hsf,hsc,mul_nonneg hθ.le huR.le]
  let V := Real.sqrt n * (C+(h*T)*(bandLength l b:ℝ)/n+spatialRate C T h θ)
  have hParts (r : S.records) : (∑ P∈S.parts r,Real.log (1+∑ x∈P,siteTilt c h l b x))≤V :=
    normalized_spatial_part_bound hn0 hu0 S r c C T h θ hCp hT hh2 hhT hθ.le huθ
      (by linarith) (hWin r) l b hl hb (fun P hm => hP h hh1 P (S.parts_nonempty r P hm) l b)
  have hWt (x : ℕ) : siteTilt c h l b x≤W := by
    unfold siteTilt
    have hb : h*band l b x≤|h| := by
      rcases band_value l b x with h0|h1
      · rw [h0,mul_zero]; exact abs_nonneg _
      · rw [h1,mul_one]; exact le_abs_self _
    exact mul_le_mul (le_max_right ..) (Real.exp_le_exp.mpr hb) (Real.exp_pos _).le
      (by positivity : 0≤max (1:ℝ) c)
  have hlog := log_partition_bound n S _ (siteTilt_pos c h l b hc)
    (δ*Real.sqrt n) (δ*Real.sqrt n) W V hW1 hWt hCount hRemoved hParts
  have hsN : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hnR
  rw [div_le_iff₀ hsN]
  have hr := mul_le_mul_of_nonneg_right hFup hsN.le
  dsimp [F,δ,V] at hlog hr
  change _≤(C+h*T*(bandLength l b:ℝ)/n+h^2*(1+T^2/C)+eps)*Real.sqrt n
  nlinarith only [hlog,hr]

#print axioms eventual_tilt_pressure_upper
end OSP.WeightedSidon
