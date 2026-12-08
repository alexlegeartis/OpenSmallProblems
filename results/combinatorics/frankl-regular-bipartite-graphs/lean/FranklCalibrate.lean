import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

open Finset
namespace OSP.Frankl

private theorem bernoulli {c : ℚ} (hc : 0≤c) (hC : c≤1) (n : ℕ) :
    1-(n : ℚ)*(1-c) ≤ c^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih hc
    have hh : 0≤(n:ℚ)*(1-c)^2 := by positivity
    nlinarith

theorem calibrate_one {c ρ : ℚ} (hc0 : 0<c) (hc : c<1) (hρ : 0<ρ)
    (t : ℕ) (ht : ρ<c^t) :
    ∃ l : ℕ, t≤l ∧ ∃ d : ℚ, c≤d ∧ d<1 ∧ c^l*d=ρ := by
  classical
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hρ hc
  have hex : ∃ n : ℕ, c^n≤ρ := ⟨n,hn.le⟩
  let N := Nat.find hex
  have hN : c^N≤ρ := Nat.find_spec hex
  have hT : t<N := by
    by_contra! hn'
    have hpow : c^t≤c^N := pow_le_pow_of_le_one hc0.le hc.le hn'
    exact (not_le_of_gt ht) (hpow.trans hN)
  let l := N-1
  have hl : l+1=N := by dsimp [l]; omega
  have hlt : l<N := by omega
  have hρc : ρ<c^l := lt_of_not_ge (fun hh => (not_le_of_gt hlt) (Nat.find_min' hex hh))
  have hpow : 0<c^l := pow_pos hc0 _
  refine ⟨l,by omega,ρ/c^l,?_,(div_lt_one hpow).mpr hρc,?_⟩
  · apply (le_div_iff₀ hpow).mpr
    simpa only [← pow_succ',hl] using hN
  · field_simp

/-- Rational marker calibrations keeping a prescribed positive absence threshold.
    The label set consists of the single common c-mask and one named d-mask per bit. -/
theorem calibrate_finitely_many {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℚ) {δ C : ℚ} (hδ : 0<δ) (hDC : δ<C)
    (hz : ∀ i, C<z i) (t : ℕ) :
    ∃ (c : ℚ) (l : ι → ℕ) (d : ι → ℚ),
      0<c ∧ c<1 ∧ (∀ i, t≤l i ∧ c≤d i ∧ d i<1 ∧ z i*c^(l i)*d i=C) ∧
      δ < C*(c*∏ i, d i) := by
  classical
  have hC : 0<C := hδ.trans hDC
  let ρ := fun i : ι => C/z i
  have hp i : 0<ρ i := div_pos hC (hC.trans (hz i))
  have hb i : ρ i<1 := (div_lt_one (hC.trans (hz i))).mpr (hz i)
  let vals : Finset ℚ := insert (δ/C) (univ.image ρ)
  have hV : vals.Nonempty := ⟨δ/C,mem_insert_self ..⟩
  let b := vals.max' hV
  have hbL : δ/C≤b := le_max' _ _ (mem_insert_self ..)
  have hbi (i : ι) : ρ i≤b :=
    le_max' _ _ (mem_insert_of_mem (mem_image_of_mem ρ (mem_univ i)))
  have hb0 : 0<b := (div_pos hδ hC).trans_le hbL
  have hbo : b<1 := by
    have hM : b∈vals := max'_mem _ _
    rcases mem_insert.mp hM with he | he
    · rw [he]
      exact (div_lt_one hC).mpr hDC
    · obtain ⟨i,_,he'⟩ := mem_image.mp he
      exact he' ▸ hb i
  let K : ℕ := max t (1+Fintype.card ι)
  let c : ℚ := 1-(1-b)/((K:ℚ)+1)
  have hK : 0<((K:ℚ)+1) := by positivity
  have hc : c<1 := by dsimp [c]; have h := div_pos (sub_pos.mpr hbo) hK; linarith
  have hbc : b<c := by
    dsimp [c]
    have h : (1-b)/((K:ℚ)+1)<1-b := (div_lt_iff₀ hK).mpr (by
      have hk : 0<(K:ℚ) := by exact_mod_cast (show 0<K from by dsimp [K]; omega)
      nlinarith [mul_pos (sub_pos.mpr hbo) hk])
    linarith
  have hc0 : 0<c := hb0.trans hbc
  have hpow : b < c^K := by
    have hbase := bernoulli hc0.le hc.le K
    have hf : (1-c)*((K:ℚ)+1) = 1-b := by dsimp [c]; field_simp; ring
    have hh : 1-b>(K:ℚ)*(1-c) := by nlinarith
    linarith
  have hcal (i : ι) : ρ i < c^t :=
    (lt_of_le_of_lt (hbi i) hpow).trans_le
      (pow_le_pow_of_le_one hc0.le hc.le (le_max_left _ _))
  have hfull := fun i => calibrate_one hc0 hc (hp i) t (hcal i)
  choose l hl d hd hdl hEq using hfull
  refine ⟨c,l,d,hc0,hc,fun i => ⟨hl i,hd i,hdl i,?_⟩,?_⟩
  · have hz0 := (hC.trans (hz i)).ne'
    have he := hEq i
    dsimp [ρ] at he
    calc
      _ = z i*(c^(l i)*d i) := by ring
      _ = C := by rw [he]; field_simp
  · have hPr : c^(Fintype.card ι) ≤ ∏ i, d i := by
      simpa only [prod_const,card_univ] using
        (Finset.prod_le_prod (s:=univ) (f:=fun _i : ι => c) (g:=d)
          (fun _ _ => hc0.le) (fun i _ => hd i))
    have hk := pow_le_pow_of_le_one hc0.le hc.le (le_max_right t (1+Fintype.card ι))
    rw [pow_add,pow_one] at hk
    have hpre := (lt_of_le_of_lt hbL hpow).trans_le (hk.trans (mul_le_mul_of_nonneg_left hPr hc0.le))
    have hhh := (div_lt_iff₀ hC).mp hpre
    linarith [mul_comm (c*∏ i,d i) C]

#print axioms calibrate_finitely_many
end OSP.Frankl
