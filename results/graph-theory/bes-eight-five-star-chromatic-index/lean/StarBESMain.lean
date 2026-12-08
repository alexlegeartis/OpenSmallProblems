import StarBESGraph
import StarBESExtremal
namespace OSP.StarBES
open Finset
open scoped Classical
noncomputable section

theorem cut_bound {V Z : Type} [Fintype V] [Fintype Z] (E : Finset (V×V))
    (χ : V×V→Z) (h : GraphStar E χ) (f : V→Bool) :
    (cut E f).card ≤ f35 (Fintype.card V+Fintype.card Z) := by
  have he := Fintype.card_congr (sideEquiv f)
  rw [Fintype.card_sum] at he
  have H := bipartite_extremal (cutTriples f E χ h) (cut_linear f E χ h) (cut_star f E χ h)
  rwa [cutTriples_card,he] at H

theorem graph_bound {V Z : Type} [Fintype V] [Fintype Z] (E : Finset (V×V))
    (χ : V×V→Z) (h : GraphStar E χ) :
    E.card ≤ 2*f35 (Fintype.card V+Fintype.card Z) := by
  obtain ⟨f,hf⟩ := exists_large_cut E h.loopless
  exact hf.trans (Nat.mul_le_mul_left _ (cut_bound E χ h f))

theorem bipartite_bound {V Z : Type} [Fintype V] [Fintype Z] (E : Finset (V×V))
    (χ : V×V→Z) (h : GraphStar E χ) (f : V→Bool)
    (hf : ∀ e∈E, f e.1 ≠ f e.2) :
    E.card ≤ f35 (Fintype.card V+Fintype.card Z) := by
  have he : cut E f=E := filter_eq_self.mpr hf
  simpa only [he] using cut_bound E χ h f

abbrev Bi (n : ℕ) := Fin n ⊕ Fin n
def completeBi (n : ℕ) : Finset (Bi n × Bi n) :=
  (univ : Finset (Fin n × Fin n)).map ⟨fun e => (.inl e.1,.inr e.2),fun _ _ h =>
    Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))⟩

theorem completeBi_card (n : ℕ) : (completeBi n).card=n*n := by simp [completeBi]
theorem complete_bound (n q : ℕ) (χ : Fin n×Fin n→Fin q) (h : GraphStar (completeEdges n) χ) :
    n*n/4 ≤ f35 (n+q) := by
  obtain ⟨f,hf⟩ := balanced_complete_cut n
  simpa [hf] using cut_bound (completeEdges n) χ h f

theorem completeBi_bound (n q : ℕ) (χ : Bi n×Bi n→Fin q) (h : GraphStar (completeBi n) χ) :
    n*n ≤ f35 (2*n+q) := by
  have H := bipartite_bound (completeBi n) χ h (Sum.elim (fun _=>false) (fun _=>true)) (by
    intro e he
    obtain ⟨p,_,rfl⟩ := mem_map.mp he
    change false ≠ true; decide)
  simpa [completeBi_card,two_mul] using H

def BES85 : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N → (f35 N:ℝ) ≤ ε*(N:ℝ)^2

theorem uniform_density (hB : BES85) (C ε : ℝ) (hC : 0≤C) (hε : 0<ε) :
    ∃ N₀ : ℕ, ∀ {V Z : Type} [Fintype V] [Fintype Z],
      N₀≤Fintype.card V → (Fintype.card Z:ℝ) ≤ C*Fintype.card V →
      ∀ (E : Finset (V×V)) (χ : V×V→Z), GraphStar E χ →
        (E.card:ℝ) ≤ ε*(Fintype.card V:ℝ)^2 := by
  let δ := ε/(2*(1+C)^2)
  obtain ⟨N₀,hN₀⟩ := hB δ (by dsimp [δ]; positivity)
  refine ⟨N₀,?_⟩
  intro V Z _ _ hv hq E χ h
  let n := Fintype.card V
  let q := Fintype.card Z
  have hnq : (n:ℝ)+q ≤ (1+C)*(n:ℝ) := by dsimp [n,q]; linarith
  have hn₀ : N₀≤n+q := hv.trans (by omega)
  have hD := hN₀ (n+q) hn₀
  push_cast at hD
  have hE : (E.card:ℝ) ≤ 2*(f35 (n+q):ℝ) := by exact_mod_cast graph_bound E χ h
  calc
    _ ≤ _ := hE
    _ ≤ 2*(δ*((n:ℝ)+q)^2) := by gcongr
    _ ≤ 2*(δ*((1+C)*(n:ℝ))^2) := by
      have hp : 0≤δ := by dsimp [δ]; positivity
      gcongr
    _ = _ := by dsimp [δ,n]; field_simp <;> ring

theorem complete_superlinear (hB : BES85) (C : ℝ) (hC : 0≤C) :
    ∃ N₀ : ℕ, ∀ n≥N₀, ∀ q : ℕ, ∀ χ : Fin n×Fin n→Fin q,
      GraphStar (completeEdges n) χ → C*n < (q:ℝ) := by
  obtain ⟨N,hN⟩ := hB (1/(16*(1+C)^2)) (by positivity)
  refine ⟨max 3 N,fun n hn q χ hh => ?_⟩
  by_contra! hq
  have hn3 : 3≤n := (le_max_left _ _).trans hn
  have hnN : N≤n+q := (le_max_right _ _).trans (hn.trans (by omega))
  have hb := hN (n+q) hnN
  have H : ((n*n/4 : ℕ):ℝ) ≤ (f35 (n+q):ℝ) := by exact_mod_cast complete_bound n q χ hh
  have hl : n*n≤8*(n*n/4) := by
    have hd := Nat.mod_add_div (n*n) 4
    have hr := Nat.mod_lt (n*n) (show 0<4 by decide)
    have hnn : 8≤n*n := by nlinarith
    omega
  have hl' : (n:ℝ)*(n:ℝ)≤8*((n*n/4 : ℕ):ℝ) := by exact_mod_cast hl
  have hq' : (n:ℝ)+q≤(1+C)*n := by linarith
  push_cast at hb
  have hpow : ((n:ℝ)+q)^2≤((1+C)*n)^2 := by gcongr
  have hF : (f35 (n+q):ℝ)≤(n:ℝ)^2/16 := by
    calc
      _ ≤ _ := hb
      _ ≤ (1/(16*(1+C)^2))*((1+C)*n)^2 := by gcongr
      _ = _ := by field_simp <;> ring
  have hpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  nlinarith

theorem completeBi_superlinear (hB : BES85) (C : ℝ) (hC : 0≤C) :
    ∃ N₀ : ℕ, ∀ n≥N₀, ∀ q : ℕ, ∀ χ : Bi n×Bi n→Fin q,
      GraphStar (completeBi n) χ → C*n < (q:ℝ) := by
  obtain ⟨N,hN⟩ := hB (1/(2*(2+C)^2)) (by positivity)
  refine ⟨max 1 N,fun n hn q χ hh => ?_⟩
  by_contra! hq
  have hnN : N≤2*n+q := (le_max_right _ _).trans (hn.trans (by omega))
  have H : (n:ℝ)*(n:ℝ)≤f35 (2*n+q) := by exact_mod_cast completeBi_bound n q χ hh
  have hb := hN (2*n+q) hnN
  push_cast at hb
  have hq' : (2:ℝ)*n+q≤(2+C)*n := by linarith
  have hpow : ((2:ℝ)*n+q)^2≤((2+C)*n)^2 := by gcongr
  have hF : (f35 (2*n+q):ℝ)≤(n:ℝ)^2/2 := by
    calc
      _ ≤ _ := hb
      _ ≤ (1/(2*(2+C)^2))*((2+C)*n)^2 := by gcongr
      _ = _ := by field_simp <;> ring
  have hpos : (0:ℝ)<n := by
    exact_mod_cast (show 0<n from lt_of_lt_of_le (by decide : 0<1) ((le_max_left _ _).trans hn))
  nlinarith

#print axioms graph_bound
#print axioms complete_bound
#print axioms completeBi_bound
#print axioms uniform_density
#print axioms complete_superlinear
#print axioms completeBi_superlinear
end
end OSP.StarBES
