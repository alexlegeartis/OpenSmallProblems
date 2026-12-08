import SmoothAsymptotic

open Filter
namespace OSP.Erdos961

theorem no_long_run (k : ℕ) : ∃ L, ∀ n, ¬ smoothRun k n L := by
  obtain ⟨p,hp,hP⟩ := Nat.exists_infinite_primes (k+1)
  refine ⟨p,fun n h => ?_⟩
  let i := if n%p=0 then 0 else p-n%p
  have hi : i < p := by
    have hl := Nat.mod_lt n hP.pos
    unfold i
    split <;> omega
  have hd : p ∣ n+i := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt hi]
    unfold i
    split
    · rename_i hmod
      simp [hmod]
    · rename_i hmod
      have hh := Nat.mod_lt n hP.pos
      rw [show n%p+(p-n%p) = p by omega, Nat.mod_self]
  exact (not_le_of_gt (by omega : k < p)) (h.2 i hi p hP hd)

/-- The literal least guaranteed nonsmooth run length. -/
noncomputable def erdosF (k : ℕ) : ℕ := by
  classical
  exact Nat.find (no_long_run k)

theorem erdosF_spec (k n : ℕ) : ¬ smoothRun k n (erdosF k) := by
  classical
  unfold erdosF
  exact Nat.find_spec (no_long_run k) n

theorem erdosF_min {k L : ℕ} (h : L < erdosF k) : ∃ n, smoothRun k n L := by
  classical
  unfold erdosF at h
  by_contra hn
  exact Nat.find_min (no_long_run k) h (fun n hn' => hn ⟨n,hn'⟩)

theorem erdosF_pos (k : ℕ) : 0 < erdosF k := by
  by_contra h
  have he : erdosF k = 0 := by omega
  have hn := erdosF_spec k (k+1)
  rw [he] at hn
  exact hn ⟨by omega,fun i hi => (Nat.not_lt_zero i hi).elim⟩

/-- Uniform upper limsup statement in its equivalent eventual-slack form. -/
theorem erdos961_sharp_upper (abc : ClassicalABC) (pnt : ThetaUpper)
    {γ C : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (gaps : PrimeGapUpper γ C) :
    ∀ D : ℝ, (2^γ*C)^(1/(1+γ)) < D →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, (erdosF k : ℝ) ≤ D*(k : ℝ)^(γ/(γ+1)) := by
  intro D hD
  let A := (2^γ*C)^(1/(1+γ))
  let D' := (A+D)/2
  have hD' : A < D' := by dsimp [D']; linarith
  have hDiff : 0 < D-D' := by dsimp [D']; linarith
  obtain ⟨k₁,hk₁⟩ := run_bound_above_constant abc pnt hγ hC hD' gaps
  have hv : 0 < γ/(γ+1) := by positivity
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hv).eventually_ge_atTop (1/(D-D')))
  obtain ⟨N,hN⟩ := exists_nat_gt B
  refine ⟨max k₁ N,?_⟩
  intro k hk
  have hkB : B ≤ (k : ℝ) := hN.le.trans (by exact_mod_cast ((le_max_right k₁ N).trans hk))
  have h := hB _ hkB
  have h1 : 1 ≤ (D-D')*(k : ℝ)^(γ/(γ+1)) := by
    simpa [mul_comm] using (div_le_iff₀ hDiff).mp h
  obtain ⟨n,hn⟩ := erdosF_min (show erdosF k-1 < erdosF k from Nat.sub_lt (erdosF_pos k) (by decide))
  have hh := hk₁ k ((le_max_left k₁ N).trans hk) n (erdosF k-1) hn
  have hcast : ((erdosF k-1 : ℕ) : ℝ)+1 = (erdosF k : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel (erdosF_pos k))
  nlinarith only [h1,hh,hcast]

theorem erdos961_cramer (abc : ClassicalABC) (pnt : ThetaUpper)
    (cramer : ∃ C : ℝ, 0 ≤ C ∧ PrimeGapUpper 2 C) :
    ∃ D : ℝ, 0 < D ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (erdosF k : ℝ) ≤ D*(k : ℝ)^(2/3 : ℝ) := by
  obtain ⟨C,hC,hg⟩ := cramer
  let A := (2^(2:ℝ)*C)^(1/(1+(2:ℝ)))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨k₀,hk₀⟩ := erdos961_sharp_upper abc pnt (by norm_num : (0:ℝ) < 2) hC hg (A+1)
    (by change A < A+1; linarith)
  refine ⟨A+1,by linarith,k₀,?_⟩
  intro k hk
  convert hk₀ k hk using 1; norm_num

#print axioms erdosF_spec
#print axioms erdosF_min
#print axioms erdos961_sharp_upper
#print axioms erdos961_cramer
end OSP.Erdos961
