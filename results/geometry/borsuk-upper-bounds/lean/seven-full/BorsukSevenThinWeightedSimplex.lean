import BorsukSevenThinMix
open scoped BigOperators
namespace OSP.Borsuk

/-- Exact vertex decomposition of nonnegative slacks at a fixed weighted mass. -/
theorem weighted_vertices {I : Type*} [Fintype I] [Nonempty I]
    (w s : I → ℝ) {W : ℝ}
    (hw : ∀ i,0<w i) (hs : ∀ i,0≤s i) (hW : ∑ i,w i*s i=W) :
    ∃ a : I → ℝ, (∀ i,0≤a i) ∧ (∑ i,a i=1) ∧
      (∀ j,s j=a j*(W/w j)) := by
  classical
  have hW₀ : 0≤W := hW ▸ Finset.sum_nonneg (fun i _=>mul_nonneg (hw i).le (hs i))
  by_cases hz : W=0
  · obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨fun j=>if j=i then 1 else 0, by intro j; by_cases hj : j=i <;> simp [hj], by simp,?_⟩
    intro j
    have hl := Finset.single_le_sum (f:=fun k=>w k*s k)
      (fun k _=>mul_nonneg (hw k).le (hs k)) (Finset.mem_univ j)
    rw [hW,hz] at hl
    have hs0 : s j=0 := le_antisymm (nonpos_of_mul_nonpos_right hl (hw j)) (hs j)
    simp [hz,hs0]
  have hp : 0<W := lt_of_le_of_ne hW₀ (fun h=>hz h.symm)
  refine ⟨fun i=>w i*s i/W,fun i=>div_nonneg (mul_nonneg (hw i).le (hs i)) hp.le,?_,?_⟩
  · rw [←Finset.sum_div,hW,div_self hz]
  · intro j
    field_simp [hz,(hw j).ne']

#print axioms weighted_vertices
end OSP.Borsuk

open scoped BigOperators
namespace OSP.Borsuk

noncomputable def seven_thin_vertex (w : Fin 7 → ℝ) (u D S : ℝ)
    (i j : Fin 6) : Fin 7 → ℝ :=
  Fin.cases 0 (fun k => -u+(if k=i then S/(w i.succ) else 0)-
    (if k=j then D/(w j.succ) else 0))

theorem seven_thin_vertex_weighted_zero {w : Fin 7 → ℝ} {u D S : ℝ}
    (hw : ∀ j,0<w j) (hW : ∑ j,w j=1) (hS : S=(1-w 0)*u+D) (i j : Fin 6) :
    ∑ k,w k*seven_thin_vertex w u D S i j k=0 := by
  classical
  rw [Fin.sum_univ_succ] at hW ⊢
  simp only [seven_thin_vertex,Fin.cases_zero,Fin.cases_succ,mul_zero,zero_add,mul_sub,mul_add,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul]
  have hsing (l : Fin 6) (b : ℝ) :
      (∑ k : Fin 6,w k.succ*(if k=l then b/w l.succ else 0))=b := by
    rw [Finset.sum_eq_single l]
    · simp only [if_true]
      field_simp [(hw l.succ).ne']
    · intro k _ hk; simp [hk]
    · simp
  rw [hsing i S,hsing j D]
  nlinarith only [hW,hS,congrArg (fun z:ℝ=>u*z) hW]

theorem seven_thin_vertex_mix {w : Fin 7 → ℝ} {u D S : ℝ}
    {s d : Fin 6 → ℝ} (hw : ∀ j,0<w j)
    (hs : ∀ j,0≤s j) (hd : ∀ j,0≤d j)
    (hS : ∑ j,w j.succ*s j=S) (hD : ∑ j,w j.succ*d j=D) :
    ∃ L : Fin 6 × Fin 6 → ℝ, (∀ q,0≤L q) ∧ (∑ q,L q=1) ∧
      ∀ k,(Fin.cases 0 (fun j=>-u+s j-d j) k)=
        ∑ q,L q*seven_thin_vertex w u D S q.1 q.2 k := by
  classical
  obtain ⟨a,ha,haW,haS⟩ := weighted_vertices (fun j=>w j.succ) s (fun j=>hw j.succ) hs hS
  obtain ⟨b,hb,hbW,hbD⟩ := weighted_vertices (fun j=>w j.succ) d (fun j=>hw j.succ) hd hD
  let L : Fin 6 × Fin 6 → ℝ := fun q=>a q.1*b q.2
  have htot : ∑ q,L q=1 := by
    rw [Fintype.sum_prod_type]
    simp only [L,← Finset.mul_sum,hbW,mul_one,haW]
  refine ⟨L,fun q=>mul_nonneg (ha q.1) (hb q.2),htot,?_⟩
  intro k
  refine Fin.cases ?_ ?_ k
  · simp [seven_thin_vertex]
  · intro l
    simp only [seven_thin_vertex,Fin.cases_succ,mul_sub,mul_add,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,htot,one_mul]
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    have hs' : (∑ i : Fin 6,∑ j : Fin 6,L (i,j)*(if l=i then S/w i.succ else 0))=s l := by
      rw [Finset.sum_eq_single l]
      · simp only [if_true,L]
        rw [show (∑ j,a l*b j*(S/w l.succ))=(a l*(S/w l.succ))*(∑ j,b j) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _=>by ring, hbW,mul_one]
        exact (haS l).symm
      · intro i _ hi; simp [Ne.symm hi]
      · simp
    have hd' : (∑ i : Fin 6,∑ j : Fin 6,L (i,j)*(if l=j then D/w j.succ else 0))=d l := by
      rw [Finset.sum_comm,Finset.sum_eq_single l]
      · simp only [if_true,L]
        rw [show (∑ j,a j*b l*(D/w l.succ))=(b l*(D/w l.succ))*(∑ j,a j) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _=>by ring, haW,mul_one]
        exact (hbD l).symm
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    rw [hs',hd']

#print axioms seven_thin_vertex_weighted_zero
#print axioms seven_thin_vertex_mix
end OSP.Borsuk

open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk

theorem seven_thin_lifted_vertex_bound {m : ℕ} {r tau u D S T : ℝ}
    (p : Fin 7 → Fin m → ℝ) (w : Fin 7 → ℝ) (G : Fin 7 → Fin 7 → ℝ)
    {s d : Fin 6 → ℝ} {x : Fin m → ℝ} {c : Fin 7 → ℝ}
    (hw : ∀ j,0<w j) (hW : ∑ j,w j=1)
    (hrow : ∀ i,∑ j,G i j*w j=1-2*r^2-w i)
    (hgs : ∀ i j,G i j=G j i)
    (hG : ∀ x,‖contactLinear G x‖≤tau*‖x‖) (htau : tau<1) (hl : 0<1-2*r^2)
    (hg : ∀ i j,2*coordinatesDot (p i) (p j)=2*r^2-1+(if i=j then 1 else 0)+G i j)
    (hs : ∀ j,0≤s j) (hd : ∀ j,0≤d j)
    (hS : ∑ j,w j.succ*s j=S) (hD : ∑ j,w j.succ*d j=D) (hrel : S=(1-w 0)*u+D)
    (hx : x=fun k=>∑ j,c j*p j k)
    (hb : ∀ k,coordinatesDot x (p k)=Fin.cases 0 (fun j=>-u+s j-d j) k)
    (hcert : ∀ (i j : Fin 6) (v : Fin 7 → ℝ), (∑ k,v k)=0 →
      (∀ k,coordinatesDot (fun l => ∑ q,v q*p q l) (p k)=seven_thin_vertex w u D S i j k) →
      energy (fun l => ∑ q,v q*p q l) < T) :
    energy x<T := by
  classical
  obtain ⟨L,hL,hLsum,hM⟩ := seven_thin_vertex_mix hw hs hd hS hD
  have hlift (q : Fin 6 × Fin 6) := gram_contact_lift p w
    (seven_thin_vertex w u D S q.1 q.2) hrow hgs hG htau hl hg
    (seven_thin_vertex_weighted_zero hw hW hrel _ _)
  choose a ha hdot using hlift
  let z (q : Fin 6 × Fin 6) (k : Fin m) := ∑ j,a q j*p j k
  have hf (k : Fin 7) : coordinatesDot x (p k)=∑ q,L q*coordinatesDot (z q) (p k) := by
    rw [hb,hM]
    exact Finset.sum_congr rfl fun q _=>by rw [show coordinatesDot (z q) (p k)=_ from hdot q k]
  exact contact_convex_certificate p L z a (fun _=>rfl) hx hL hLsum hf
    (fun q=>hcert q.1 q.2 (a q) (ha q) (hdot q))

#print axioms seven_thin_lifted_vertex_bound
end OSP.Borsuk
