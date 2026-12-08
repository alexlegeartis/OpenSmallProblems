import GaussianSupport
namespace OSP.GaussianArc
noncomputable section
local notation "G" => GaussianInt
local notation "ι" => GaussianInt.toComplex

/-- Aggregate complex affine-chart form of truncated rational-point Vojta over Q(i).
The actual points evaluated are ratios of coprime nonzero Gaussian integers. -/
def GaussianProductVojta : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ δ : ℝ, 0 < δ →
    ∃ (c : ℝ) (F : MvPolynomial (Fin m) ℂ), F ≠ 0 ∧
      ∀ u v : Fin m → G,
        (∀ i, u i ≠ 0 ∧ v i ≠ 0 ∧ u i ≠ v i ∧ IsCoprime (u i) (v i)) →
        MvPolynomial.eval (fun i => ι (u i) / ι (v i)) F ≠ 0 →
        (1-δ)*(∑ i, Real.log (max (absG (u i)) (absG (v i)))) ≤
          Real.log (absG (gaussianRad (∏ i, u i * v i * (u i-v i)))) + c

theorem log_absG_prod {m : ℕ} (f : Fin m → G) (hf : ∀ i, f i ≠ 0) :
    Real.log (absG (∏ i, f i)) = ∑ i, Real.log (absG (f i)) := by
  classical
  rw [show absG (∏ i, f i) = ∏ i, absG (f i) by simp [absG, map_prod, norm_prod]]
  exact Real.log_prod (fun i _ => (absG_pos (hf i)).ne')

theorem large_chord_bound (hV : GaussianProductVojta) (η : ℝ) (he : 0 < η) :
    ∃ (B : ℝ) (C : ℕ), 1 ≤ B ∧ ∀ R > B, ∀ S : Finset G,
      (∀ z ∈ S, absG z = R) →
      (∀ z ∈ S, ∀ w ∈ S, absG (z-w) ≤ R^(1-η)) → S.card ≤ C := by
  classical
  obtain ⟨m,δ,hm,hδ,hc⟩ := choose_parameters η he
  obtain ⟨c,F,hF,hv⟩ := hV m hm δ hδ
  obtain ⟨B,hB,hgrid⟩ := finite_gap_grid η δ c hδ hc F hF
  refine ⟨B,F.totalDegree+1,hB,?_⟩
  intro R hR S hs hshort
  by_cases hS : S.Nonempty
  · obtain ⟨w,hw⟩ := hS
    have hRp : 0 < R := by linarith
    have hw₀ : ι w ≠ 0 := norm_pos_iff.mp (show 0 < absG w by rwa [hs w hw])
    let emb : G ↪ ℂ := ⟨fun z => ι z / ι w, fun x y eq =>
      GaussianInt.toComplex_injective ((div_left_inj' hw₀).mp eq)⟩
    let T := (S.erase w).map emb
    have hTc := hgrid R hR T (by
      intro z hz hout
      have hchoice (i : Fin m) : ∃ x : G, x ∈ S ∧ x ≠ w ∧ z i = ι x / ι w := by
        obtain ⟨x,hx,hxe⟩ := Finset.mem_map.mp (hz i)
        exact ⟨x,(Finset.mem_erase.mp hx).2,(Finset.mem_erase.mp hx).1,hxe.symm⟩
      choose x hxS hxw hxz using hchoice
      have hr (i : Fin m) := same_norm_ratio hRp (hs (x i) (hxS i)) (hs w hw) (hxw i)
        (hshort (x i) (hxS i) w hw)
      choose u v hu hv₀ huv hcop hux hvw hratio habs hupper hgap using hr
      refine ⟨fun i => Real.log (absG (v i)),hupper,?_⟩
      let n : G := (w.norm : G)
      have hnabs : absG n = R^2 := by
        unfold n absG
        rw [← hs w hw]; unfold absG; rw [Complex.sq_norm]
        simp [abs_of_nonneg (Complex.normSq_nonneg _)]
      have hn : n ≠ 0 := by intro h; simp [h,absG] at hnabs; nlinarith
      have hxd (i : Fin m) : u i ∣ n := (hux i).trans (by
        have hnorm : (x i).norm = w.norm := by
          exact_mod_cast (show ((x i).norm : ℝ) = (w.norm : ℝ) by
            rw [GaussianInt.intCast_real_norm,GaussianInt.intCast_real_norm,← Complex.sq_norm,← Complex.sq_norm]
            change (absG (x i))^2 = (absG w)^2
            rw [hs _ (hxS i),hs _ hw])
        unfold n
        rw [← hnorm]
        exact divides_norm_cast)
      have hwd (i : Fin m) : v i ∣ n := (hvw i).trans divides_norm_cast
      have heval : (fun i => ι (u i) / ι (v i)) = z := funext (fun i => (hratio i).trans (hxz i).symm)
      have hraw := hv u v (fun i => ⟨hu i,hv₀ i,huv i,hcop i⟩) (heval.symm ▸ hout)
      have hD : (∏ i, (u i-v i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (huv i))
      have hrad : gaussianRad (∏ i, u i * v i * (u i-v i)) ≠ 0 := by
        intro h
        have hh := shared_support hm n hn u v hxd hwd huv
        rw [h,zero_dvd_iff] at hh
        exact mul_ne_zero hn hD hh
      have hrbound := Real.log_le_log (absG_pos hrad)
        (absG_dvd (shared_support hm n hn u v hxd hwd huv) (mul_ne_zero hn hD))
      rw [absG_mul,Real.log_mul (absG_pos hn).ne' (absG_pos hD).ne',
        hnabs,Real.log_pow,log_absG_prod _ (fun i => sub_ne_zero.mpr (huv i))] at hrbound
      simp_rw [habs, max_self] at hraw
      have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hgap i)
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
      push_cast at hrbound ⊢
      linarith)
    change ((S.erase w).map emb).card ≤ F.totalDegree at hTc
    rw [Finset.card_map, Finset.card_erase_of_mem hw] at hTc
    have hp := Finset.card_pos.mpr (⟨w,hw⟩ : S.Nonempty)
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

#print axioms large_chord_bound
end
end OSP.GaussianArc
