import Green25FullPalette

open scoped BigOperators
namespace OSP.Green25

theorem actual_multiscale_coloring (N : ℕ) (hN : 1<N) (β : ℝ) (hβ : 0≤β)
    (hb : 2≤Nat.clog 2 N)
    (hl : 1≤Real.log (Nat.clog 2 N:ℝ))
    (hbudget : 512*((Nat.clog 2 N:ℝ)^β+Real.log (Nat.clog 2 N:ℝ))*
      Real.log (Nat.clog 2 N:ℝ)^4 ≤ (Nat.clog 2 N:ℝ)) :
    ∃ k : ℕ, ∃ c : Fin N → Fin k,
      ((sameColorSums c).card:ℝ) ≤ (N:ℝ)/100 * Real.exp (-(Real.log (N:ℝ)^β)) ∧
      Real.log (k:ℝ) ≤ 168*(Nat.clog 2 N:ℝ)^(4/5:ℝ)*
        (16*((Nat.clog 2 N:ℝ)^β+Real.log (Nat.clog 2 N:ℝ))*Real.log (Nat.clog 2 N:ℝ)^4)^(1/5:ℝ) := by
  classical
  let b := Nat.clog 2 N
  let l := Real.log (b:ℝ)
  let u := 16*((b:ℝ)^β+l)
  let F := ((b:ℝ)/(u*l^4))^(1/5:ℝ)
  let m := ⌊F⌋₊
  let d := b/m
  let r := b%m
  let H := 2^r
  let M := H*(2^m)^d
  let L := b+1
  let δ := Real.sqrt (Real.sqrt (u/(d:ℝ)))
  let t := ⌈19*δ*(d:ℝ)⌉₊
  let v := Real.log (N:ℝ)^β
  have hbr : (2:ℝ)≤b := by exact_mod_cast hb
  have hu : 1≤u := by
    have hp : 1≤(b:ℝ)^β := Real.one_le_rpow (by linarith) hβ
    dsimp [u]; linarith
  have hu0 : 0<u := by linarith
  have hl0 : 0<l := by linarith
  have hb' : 32*(u*l^4)≤(b:ℝ) := by
    change 32*(16*((b:ℝ)^β+l)*l^4)≤(b:ℝ)
    rw [show 32*(16*((b:ℝ)^β+l)*l^4)=512*((b:ℝ)^β+l)*l^4 by ring]
    exact hbudget
  obtain ⟨hF,hpow,hF2,hFu,hFl,hFs⟩ := actual_real_scale (b:ℝ) u l hu hl hb'
  obtain ⟨hm,hmF,hFm⟩ := fifth_floor_bounds F hF
  have hm0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  have hF0 : 0<F := by linarith
  have hmb : m*m≤b := by
    have hcast := (pow_le_pow_left₀ hmR.le hmF 2).trans hF2
    rw [pow_two] at hcast
    exact_mod_cast hcast
  obtain ⟨hmd,hdhi,hdlo⟩ := division_scale_bounds b m hm0 hmb
  have hd : 2≤d := hm.trans hmd
  have hd0 : 0<d := by omega
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd0
  have hmb' : m≤b := hmd.trans (Nat.div_le_self _ _)
  have hdr : r≤d := (Nat.mod_lt b hm0).le.trans hmd
  have hdu : u≤(d:ℝ) := by
    have h1 : 2*(m:ℝ)*u ≤ (b:ℝ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmF (by norm_num)) hu0.le).trans hFu
    apply le_of_mul_le_mul_left (a := 2*(m:ℝ)) (h1.trans hdlo) (by positivity)
  have hdl : l≤(d:ℝ) := by
    have h1 : 2*(m:ℝ)*l ≤ (b:ℝ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmF (by norm_num)) hl0.le).trans hFl
    apply le_of_mul_le_mul_left (a := 2*(m:ℝ)) (h1.trans hdlo) (by positivity)
  have hδ : 0≤δ := Real.sqrt_nonneg _
  have huδ : u≤δ*d := (admissible_cutoffs (d:ℝ) u hdR hu0.le hdu).2
  have hv : v≤(b:ℝ)^β := log_input_to_power_bound N hN β hβ
  obtain ⟨_,hlu,hlv⟩ := actual_log_cutoffs (b:ℝ) (m:ℝ) v β hbr
    (by exact_mod_cast (show 1≤m by omega)) (by exact_mod_cast hmb') hβ hv
  obtain ⟨hsc,hdF⟩ := rounded_fifth_power_scale (b:ℝ) u l F (m:ℝ) (d:ℝ)
    hu0 hl0 hF0 hmR hdR hpow hmF hFm hdlo hdhi
  obtain ⟨_,hNM,hMN,hML⟩ := binary_scale_integer N m hN
  have hbal : 2*Real.sqrt (d*u)≤3*δ^2*(d:ℝ) := by
    have h := sqrt_fourth_balances (d:ℝ) u hdR hu0.le
    change δ^2*(d:ℝ)=Real.sqrt (d*u) at h
    rw [mul_assoc,h]
    have hv := Real.sqrt_nonneg ((d:ℝ)*u)
    linarith
  have hδt : 19*δ*(d:ℝ)≤(t:ℝ) := Nat.le_ceil _
  have htδ : (t:ℝ)≤20*δ*(d:ℝ) := by
    have h := Nat.ceil_lt_add_one (show 0≤19*δ*(d:ℝ) by positivity)
    change (t:ℝ)<19*δ*(d:ℝ)+1 at h
    linarith
  have hLd : Real.log (L:ℝ)≤2*(d:ℝ) := by
    have hL' : (L:ℝ)≤(b:ℝ)^2 := by
      dsimp [L]; push_cast
      nlinarith [mul_le_mul_of_nonneg_right hbr (show 0≤(b:ℝ) by positivity)]
    have h := Real.log_le_log (show 0<(L:ℝ) by dsimp [L]; positivity) hL'
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hld : Real.log (d:ℝ)≤l := Real.log_le_log hdR (by exact_mod_cast Nat.div_le_self b m)
  have hprob := density_parameter_bound m u (δ*d) hlu huδ hu0.le hm0
  have hH : 0<H := by dsimp [H]; positivity
  obtain ⟨J,hJ,c,hc⟩ := multiscale_finite_bound N H m d L t hH hm hd0 hNM hML δ u hδ hu0.le hbal hδt (by simpa only [neg_mul] using hprob)
  let S := 1 + ∑ j ∈ (Finset.range (t+1)).filter (fun j => 0 < j), d.choose j
  let C := CompoundPalette J H d m S
  change Fin N → C at c
  let k := Fintype.card C
  let e : C ≃ Fin k := Fintype.equivFin _
  have hJ0 : 0<J.card := by
    have x : Fin N := ⟨0,by omega⟩
    exact Finset.card_pos.mpr ⟨(c x).1.val,(c x).1.property⟩
  have hsame : sameColorSums (fun i => e (c i)) = sameColorSums c := by
    unfold sameColorSums
    simp only [Equiv.apply_eq_iff_eq]
  have hlp := full_palette_log J L r d m t δ l hJ0 hJ hd hdr hld hLd hδ htδ hsc
  have hs := output_parameter_bound (N:ℝ) (M:ℝ) (L:ℝ) (m:ℝ) u v
    (by positivity) (by positivity) (by exact_mod_cast hMN)
    (by dsimp [L]; positivity) hmR hu0.le (by dsimp [L]; push_cast; exact hlv)
  refine ⟨k,(fun i => e (c i)),?_ ,?_⟩
  · rw [hsame]
    apply hc.trans
    refine le_trans ?_ hs
    have hms : ((m-1:ℕ):ℝ)≤(m:ℝ) := by exact_mod_cast Nat.sub_le m 1
    gcongr
  · change Real.log (k:ℝ)≤168*(b:ℝ)^(4/5:ℝ)*(u*l^4)^(1/5:ℝ)
    change Real.log (k:ℝ)≤84*(d:ℝ) at hlp
    refine hlp.trans ?_
    have hh : (d:ℝ)≤2*((b:ℝ)/F) := by simpa only [mul_div_assoc] using hdF
    change (b:ℝ)/F=(b:ℝ)^(4/5:ℝ)*(u*l^4)^(1/5:ℝ) at hFs
    rw [hFs] at hh
    calc
      84*(d:ℝ) ≤ 84*(2*((b:ℝ)^(4/5:ℝ)*(u*l^4)^(1/5:ℝ))) :=
        mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := by ring

#print axioms actual_multiscale_coloring
end OSP.Green25
