import LeeNoelEffectiveSound
namespace OSP.LeeNoel
noncomputable section
open Set Filter
open scoped Topology

def meshError (s : ℕ) : ℝ := 1/(s+20:ℕ)

theorem meshError_zero : Tendsto meshError atTop (𝓝 0) := by
  have hshift : Tendsto (fun n : ℕ => n+20) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono (fun n h => by omega)
  change Tendsto (fun n : ℕ => 1 / ((n+20:ℕ):ℝ)) atTop (𝓝 0)
  simpa only [Function.comp_def] using
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp hshift

theorem lowerCertificate_complete (hc : ProfileCompactInput) {L : ℝ} (hL : L ∈ Icc 0 R)
    (hinf : ∀ r ∈ Icc (0:ℝ) L, ¬ feasible r) :
    ∃ s : ℕ, ∀ m : ℕ, lowerCertificate L (meshError s) m s := by
  by_contra! hn
  have hb : ∀ s : ℕ, ∃ (W : Graphon) (j : Fin (s+1)),
     (profile W).x ∈ Icc (1/10-meshError s) (1/3+meshError s) ∧
     ¬ rejected (meshError s) (ratePoint L s j) (ratePoint L s (j+1:ℕ)) W := by
    intro s
    obtain ⟨m,hm⟩ := hn s
    unfold lowerCertificate at hm
    push_neg at hm
    obtain ⟨G,j,hj,hbad⟩ := hm
    exact ⟨ofFinite m G,j,hj,hbad⟩
  choose W j hW using hb
  let u := fun s => ratePoint L s (j s)
  let v := fun s => ratePoint L s ((j s:ℕ)+1)
  have hu s : u s ∈ Icc (0:ℝ) L := by
    constructor
    · exact div_nonneg (mul_nonneg hL.1 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · apply (div_le_iff₀ (show (0:ℝ)<(s+1:ℕ) by positivity)).2
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (j s).isLt.le) hL.1
  let point := fun s => (tripleProfile (W s),u s)
  have hK : IsCompact ((Set.range tripleProfile) ×ˢ Icc (0:ℝ) L) := hc.prod isCompact_Icc
  obtain ⟨⟨z,r⟩,⟨⟨V,hV⟩,hr⟩,φ,hφ,hlim⟩ :=
    hK.tendsto_subseq (x := point) (fun s => ⟨⟨W s,rfl⟩,hu s⟩)
  change tripleProfile V = z at hV
  subst z
  have hφlim : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have he := meshError_zero.comp hφlim
  have hU : Tendsto (fun n => u (φ n)) atTop (𝓝 r) := (continuous_snd.tendsto _).comp hlim
  have hX : Tendsto (fun n => (profile (W (φ n))).x) atTop (𝓝 (profile V).x) :=
    ((continuous_fst.comp continuous_fst).tendsto _).comp hlim
  have hA : Tendsto (fun n => A (profile (W (φ n)))) atTop (𝓝 (A (profile V))) := by
    exact (continuous_const.mul (continuous_fst.comp (continuous_snd.comp continuous_fst))).tendsto _ |>.comp hlim
  have hB : Tendsto (fun n => B (profile (W (φ n)))) atTop (𝓝 (B (profile V))) := by
    exact (continuous_const.mul (continuous_snd.comp (continuous_snd.comp continuous_fst))).tendsto _ |>.comp hlim
  have hVrate : Tendsto (fun n => v (φ n)) atTop (𝓝 r) := by
    have hD : Tendsto (fun n : ℕ => L/(n+1:ℕ)) atTop (𝓝 0) := by
      have hshift : Tendsto (fun n : ℕ => n+1) atTop atTop :=
        tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono (fun n h => by omega)
      simpa only [Function.comp_def] using
        (tendsto_const_div_atTop_nhds_zero_nat L).comp hshift
    have hD' : ∀ n, v n = u n + L/(n+1:ℕ) := by intro n; simp [u,v,ratePoint]; ring
    simpa only [hD',add_zero,Function.comp_def] using hU.add (hD.comp hφlim)
  have hx : (profile V).x ∈ Icc (1/10:ℝ) (1/3) := by
    constructor
    · have hlow : Tendsto (fun n => 1/10-meshError (φ n)) atTop (𝓝 (1/10:ℝ)) := by
        simpa only [Function.comp_def,sub_zero] using tendsto_const_nhds.sub he
      exact le_of_tendsto_of_tendsto hlow hX (Eventually.of_forall fun n => (hW (φ n)).1.1)
    · have hhi : Tendsto (fun n => 1/3+meshError (φ n)) atTop (𝓝 (1/3:ℝ)) := by
        simpa only [Function.comp_def,add_zero] using tendsto_const_nhds.add he
      exact le_of_tendsto_of_tendsto hX hhi (Eventually.of_forall fun n => (hW (φ n)).1.2)
  have hp0 : P (profile V).x ≠ 0 := ne_of_gt (by unfold P; linarith [hx.1])
  have hq0 : Q (profile V).x ≠ 0 := ne_of_gt (by unfold Q; linarith [hx.2])
  have hAn : 0 ≤ A (profile V) := mul_nonneg (by norm_num) (triangle_bounds V).1
  have hBn : 0 ≤ B (profile V) := mul_nonneg (by norm_num) (triangle_bounds _).1
  have hPa : Tendsto (fun n => P ((profile (W (φ n))).x-meshError (φ n))) atTop (𝓝 (P (profile V).x)) := by
    simpa only [P,Function.comp_def,sub_zero] using tendsto_const_nhds.add (hX.sub he)
  have hQa : Tendsto (fun n => Q ((profile (W (φ n))).x+meshError (φ n))) atTop (𝓝 (Q (profile V).x)) := by
    simpa only [Q,Function.comp_def,add_zero] using tendsto_const_nhds.sub (hX.add he)
  have hZ : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hRa := (hZ.max (hA.sub he)).mul (hPa.rpow hU (Or.inl hp0))
  have hSa := (hZ.max (hB.sub he)).mul (hQa.rpow hVrate (Or.inl hq0))
  have hra := le_of_tendsto hRa (Eventually.of_forall fun n =>
    le_of_not_gt ((not_or.mp (hW (φ n)).2).1))
  have hsa := le_of_tendsto hSa (Eventually.of_forall fun n =>
    le_of_not_gt ((not_or.mp (hW (φ n)).2).2))
  have hw : weak (profile V).x (A (profile V)) (B (profile V)) r := by
    refine ⟨?_,?_⟩
    · simpa only [sub_zero,max_eq_right hAn,red] using hra
    · simpa only [sub_zero,max_eq_right hBn,blue] using hsa
  exact hinf r hr ⟨⟨hr.1,hr.2.trans hL.2⟩,V,hx,hw⟩

#print axioms lowerCertificate_complete
end
end OSP.LeeNoel
