import Green25Asymptotic

open Filter
namespace OSP.Green25

noncomputable def sameColorSumsOneBased {N k : ℕ} (c : Fin N → Fin k) : Finset ℕ :=
  ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2 ∧ c p.1 = c p.2)).image
    (fun p => ((p.1 : ℕ)+1)+((p.2 : ℕ)+1))

theorem one_based_sum_card {N k : ℕ} (c : Fin N → Fin k) :
    (sameColorSumsOneBased c).card = (sameColorSums c).card := by
  unfold sameColorSumsOneBased sameColorSums
  have hinj : Function.Injective (fun n : ℕ => n+2) := by
    intro i j h
    change i+2=j+2 at h
    omega
  have hh : (fun p : Fin N × Fin N => ((p.1:ℕ)+1)+((p.2:ℕ)+1)) =
      (fun n : ℕ => n+2) ∘ (fun p : Fin N × Fin N => (p.1:ℕ)+(p.2:ℕ)) := by
    funext p
    change ((p.1:ℕ)+1)+((p.2:ℕ)+1) = ((p.1:ℕ)+(p.2:ℕ))+2
    omega
  rw [hh,←Finset.image_image]
  exact Finset.card_image_of_injective _ hinj

theorem compress_green25_colors {N k : ℕ} (hN : 0<N) (c : Fin N → Fin k) :
    ∃ j≤k, 0<j ∧ ∃ c' : Fin N → Fin j, Function.Surjective c' ∧
       sameColorSums c' = sameColorSums c := by
  classical
  let J := Finset.univ.image c
  let f (x : Fin N) : J := ⟨c x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
  let j := Fintype.card J
  let e : J ≃ Fin j := Fintype.equivFin _
  have hJ : j≤k := by
    dsimp [j]
    simp only [Fintype.card_coe]
    calc
      J.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := by simp
  have hj : 0<j := Fintype.card_pos_iff.mpr ⟨f ⟨0,hN⟩⟩
  refine ⟨j,hJ,hj,(fun x => e (f x)),?_ ,?_⟩
  · intro a
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (e.symm a).property
    refine ⟨x,?_⟩
    change e (f x) = a
    exact (congrArg e (Subtype.ext hx)).trans (e.apply_symm_apply _)
  · unfold sameColorSums
    simp [f,Subtype.ext_iff]

/-- Green Problem 25, upper-bound (counterexample) side, with nonempty classes. -/
theorem green25_nonempty_partition (β : ℝ) (hβ : 0≤β) (hβ' : β<1) :
    ∀ᶠ N : ℕ in atTop, ∃ k : ℕ, 0<k ∧ ∃ c : Fin N → Fin k, Function.Surjective c ∧
      ((sameColorSumsOneBased c).card:ℝ) ≤ (N:ℝ)/100 * Real.exp (-(Real.log (N:ℝ)^β)) ∧
      Real.log (k:ℝ) ≤ 3024*Real.log (N:ℝ)^(4/5:ℝ)*
        ((Real.log (N:ℝ)^β+Real.log (Real.log (N:ℝ)))*(Real.log (Real.log (N:ℝ)))^4)^(1/5:ℝ) := by
  filter_upwards [green25_multiscale_bounds β hβ hβ',eventually_ge_atTop (1:ℕ)] with N hN hN'
  obtain ⟨k,c,hc,hk⟩ := hN
  obtain ⟨j,hjk,hj,c',hs,hcc⟩ := compress_green25_colors (show 0<N by omega) c
  refine ⟨j,hj,c',hs,?_,?_⟩
  · rwa [one_based_sum_card,hcc]
  · exact (Real.log_le_log (by exact_mod_cast hj) (by exact_mod_cast hjk)).trans hk

#print axioms green25_nonempty_partition
end OSP.Green25
