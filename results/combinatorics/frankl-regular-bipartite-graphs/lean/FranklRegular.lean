import FranklHypergraphCounts

open Finset Function
open scoped BigOperators
namespace OSP.Frankl.ReadScheme
noncomputable section

variable {P I β : Type} [Fintype P] [Fintype I] [Fintype β]
  [DecidableEq P] [DecidableEq I] [DecidableEq β]
variable (S : ReadScheme P I) {k : ℕ}

abbrev OrbitPositions (p : P) (i : I) (k : ℕ) :=
  Fin k × ({q // q∈S.mask p i}→Fin k)

def orbitSize (p : P) (i : I) (k : ℕ) : ℕ :=
  Fintype.card (S.OrbitPositions p i k)

def probAbsent (q : β→ℚ) (test : β→Prop) : ℚ :=
  ∑ b ∈ @Finset.filter β (fun b => ¬test b) (fun b => Classical.propDecidable _) univ, q b

theorem orbitSize_eq (p : P) (i : I) (k : ℕ) :
    S.orbitSize p i k = k * ∏ _q : {q // q∈S.mask p i}, k := by
  simp [orbitSize, Fintype.card_pi]

theorem local_absence_count (q : β→ℚ) (m : β→ℕ) (w : Fin k→β)
    (hw : ExactType m w) (hq : ∀ b, (m b:ℚ)=k*q b) (test : β→Prop) :
    (by classical exact ((univ.filter (fun j => ¬test (w j))).card : ℚ)) =
      (k:ℚ)*probAbsent q test := by
  classical
  rw [exactType_event_histogram hw (fun b => ¬test b),Nat.cast_sum]
  simp only [hq,probAbsent,mul_sum]
  apply sum_congr (by ext; simp)
  intros
  rfl

theorem orbit_proportion (data : β→I→Prop) (mark : β→Prop) (q : P→β→ℚ) (m : P→β→ℕ)
    (hmq : ∀ p b, (m p b:ℚ)=k*q p b)
    (w : OutTape (k:=k) m) (p : P) (i : I) :
    (S.absentOrbit data mark w.val p i : ℚ) =
      (S.orbitSize p i k : ℚ) *
      (probAbsent (q p) (fun b => data b i) *
        ∏ r : {r // r∈S.mask p i}, probAbsent (q r.val) mark) := by
  classical
  have htype (r : P) := (mem_tapeTypes m w.val).mp w.property r
  rw [S.absent_orbit_card,Nat.cast_mul,Nat.cast_prod,
    local_absence_count (q p) (m p) (w.val p) (htype p) (hmq p) (fun b => data b i),
    S.orbitSize_eq,Nat.cast_mul,Nat.cast_prod]
  have hh (r : {r // r∈S.mask p i}) :=
    local_absence_count (q r.val) (m r.val) (w.val r.val) (htype r.val) (hmq r.val) mark
  simp only [hh,prod_mul_distrib]
  ring

theorem absent_partition (B : Finset (S.Coord k)) :
    Fintype.card (S.Coord k) - B.card = ∑ p, ∑ i, (S.orbitAbsentSet B p i).card := by
  classical
  let U : Finset (S.Coord k) := univ \ B
  have hU : U.card=Fintype.card (S.Coord k)-B.card := by
    simp [U,card_sdiff_of_subset (subset_univ B)]
  let orbit : S.Coord k → P×I := fun o => (o.1,o.2.1)
  have hSplit := card_eq_sum_card_fiberwise (f:=orbit) (s:=U) (t:=univ)
    (fun _ _ => mem_univ _)
  rw [← hU,hSplit,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro i _
  apply card_bij (fun o h => by
    have hb := (mem_filter.mp h).2
    cases o with
    | mk p' o' =>
      cases o' with
      | mk i' v =>
        have hp : p'=p := congrArg Prod.fst hb
        have hi : i'=i := congrArg Prod.snd hb
        subst p'
        subst i'
        exact v)
  · rintro ⟨p',i',v⟩ h
    have hp : p'=p := congrArg Prod.fst (mem_filter.mp h).2
    have hi : i'=i := congrArg Prod.snd (mem_filter.mp h).2
    subst p'
    subst i'
    simpa [orbitAbsentSet,U] using (mem_filter.mp h).1
  · rintro ⟨p',i',u⟩ hu ⟨p'',i'',v⟩ hv he
    have hp : p'=p := congrArg Prod.fst (mem_filter.mp hu).2
    have hi : i'=i := congrArg Prod.snd (mem_filter.mp hu).2
    have hp' : p''=p := congrArg Prod.fst (mem_filter.mp hv).2
    have hi' : i''=i := congrArg Prod.snd (mem_filter.mp hv).2
    subst p'; subst i'; subst p''; subst i''
    exact congrArg (fun v : S.OrbitPositions p i k => (⟨p,i,v⟩ : S.Coord k)) he
  · intro x hx
    refine ⟨⟨p,i,x⟩,mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
    simpa [orbitAbsentSet,U] using hx

theorem card_coords : Fintype.card (S.Coord k) = ∑ p, ∑ i, S.orbitSize p i k := by
  simp only [ReadScheme.Coord,Fintype.card_sigma,orbitSize]

theorem generator_card_formula (data : β→I→Prop) (mark : β→Prop) (q : P→β→ℚ) (m : P→β→ℕ)
    (hmq : ∀ p b, (m p b:ℚ)=k*q p b) (θ : ℚ)
    (hθ : ∀ p i, probAbsent (q p) (fun b => data b i) *
      (∏ r : {r // r∈S.mask p i}, probAbsent (q r.val) mark)=θ)
    (w : OutTape (k:=k) m) :
    ((S.edge data mark m w).card : ℚ) = (1-θ)*Fintype.card (S.Coord k) := by
  have hPart := S.absent_partition (S.edge data mark m w)
  have hc : (S.edge data mark m w).card≤Fintype.card (S.Coord k) := by
    simpa using card_le_card (subset_univ (S.edge data mark m w))
  have hCast := congrArg (fun x : ℕ => (x:ℚ)) hPart
  rw [Nat.cast_sub hc,Nat.cast_sum] at hCast
  push_cast at hCast
  simp only [S.orbit_absent_edge, S.orbit_proportion data mark q m hmq, hθ, ← sum_mul] at hCast
  have hTot : (Fintype.card (S.Coord k):ℚ) = ∑ p, ∑ i, (S.orbitSize p i k:ℚ) := by
    exact_mod_cast S.card_coords (k:=k)
  linarith [show (∑ p, ∑ i, (S.orbitSize p i k:ℚ))*θ = (Fintype.card (S.Coord k):ℚ)*θ by rw [hTot]]

def generators (data : β→I→Prop) (mark : β→Prop) (m : P→β→ℕ) :
    Finset (Finset (S.Coord k)) :=
  univ.image (S.edge data mark m)

theorem generators_invariant (data : β→I→Prop) (mark : β→Prop) (m : P→β→ℕ) :
    S.ClosureInvariant (S.generators data mark m (k:=k)) := by
  intro σ B hB
  obtain ⟨w,_,rfl⟩ := mem_image.mp hB
  exact mem_image.mpr ⟨tapePermute m σ w,mem_univ _,S.edge_permute_eq data mark m σ w⟩

theorem generator_column_absent (data : β→I→Prop) (mark : β→Prop) (q : P→β→ℚ) (m : P→β→ℕ)
    (hmq : ∀ p b, (m p b:ℚ)=k*q p b) (θ : ℚ)
    (hθ : ∀ p i, probAbsent (q p) (fun b => data b i) *
      (∏ r : {r // r∈S.mask p i}, probAbsent (q r.val) mark)=θ)
    (o : S.Coord k) :
    (S.countAbsent (S.generators data mark m) o : ℚ) =
      θ*(S.generators data mark m (k:=k)).card := by
  classical
  obtain ⟨p,i,x⟩ := o
  let U := S.generators data mark m (k:=k)
  have hAvg := S.orbit_average_count (S.generators_invariant data mark m) p i x
  have hA := congrArg (fun z : ℕ => (z:ℚ)) hAvg
  push_cast at hA
  change (∑ B∈U, ((S.orbitAbsentSet B p i).card:ℚ)) =
    (S.orbitSize p i k:ℚ)*S.countAbsent U ⟨p,i,x⟩ at hA
  have hr (B : Finset (S.Coord k)) (hB : B∈U) :
      ((S.orbitAbsentSet B p i).card:ℚ) = (S.orbitSize p i k:ℚ)*θ := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hB
    rw [S.orbit_absent_edge,S.orbit_proportion data mark q m hmq,hθ]
  rw [sum_congr rfl hr,sum_const,nsmul_eq_mul] at hA
  have hD : (S.orbitSize p i k:ℚ) ≠ 0 := by
    letI : Nonempty (S.OrbitPositions p i k) := ⟨x⟩
    exact_mod_cast (Fintype.card_pos (α:=S.OrbitPositions p i k)).ne'
  apply mul_left_cancel₀ hD
  linear_combination -hA

theorem incidence_degree_formula
    (data : β→I→Prop) (mark : β→Prop) (q : P→β→ℚ) (m : P→β→ℕ)
    (hmq : ∀ p b, (m p b:ℚ)=k*q p b) (θ : ℚ)
    (hθ : ∀ p i, probAbsent (q p) (fun b => data b i) *
      (∏ r : {r // r∈S.mask p i}, probAbsent (q r.val) mark)=θ)
    (hinj : Injective (S.edge data mark m (k:=k))) (o : S.Coord k) :
    ((Bipartite.rightNeighbors (incidence (S.edge data mark m)) o).card : ℚ) =
      (1-θ)*Fintype.card (OutTape (k:=k) m) := by
  classical
  let U := S.generators data mark m (k:=k)
  have hN : U.card=Fintype.card (OutTape (k:=k) m) := by
    simp [U,generators,card_image_of_injective _ hinj]
  have hC : (Bipartite.rightNeighbors (incidence (S.edge data mark m)) o).card =
      (U.filter (fun B => o∈B)).card := by
    apply card_bij (fun w _ => S.edge data mark m w)
    · intro w hw
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),((Bipartite.mem_rightNeighbors (R:=incidence (S.edge data mark m (k:=k))) (e:=w) (x:=o)).mp hw)⟩
    · exact fun _ _ _ _ he => hinj he
    · intro B hB
      obtain ⟨w,_,rfl⟩ := mem_image.mp (mem_filter.mp hB).1
      exact ⟨w,((Bipartite.mem_rightNeighbors (R:=incidence (S.edge data mark m (k:=k))) (e:=w) (x:=o)).mpr (mem_filter.mp hB).2),rfl⟩
  have hPart := congrArg (fun n : ℕ => (n:ℚ)) (card_filter_add_card_filter_not (s:=U) (fun B => o∈B))
  have hAbs := S.generator_column_absent data mark q m hmq θ hθ o
  change (S.countAbsent U o:ℚ) = θ*U.card at hAbs
  push_cast at hPart
  change ((U.filter (fun B => o∈B)).card:ℚ) + S.countAbsent U o = U.card at hPart
  rw [hC,← hN]
  linarith

theorem probAbsent_eq_indicator (q : β→ℚ) (test : β→Prop) [DecidablePred test] :
    probAbsent q test = ∑ b, if ¬test b then q b else 0 := by
  classical
  change (∑ b ∈ @Finset.filter β (fun b => ¬test b) (fun b => Classical.propDecidable _) univ, q b) = _
  refine (@Finset.sum_filter β ℚ univ _ (fun b => ¬test b)
    (fun b => Classical.propDecidable _) q).trans ?_
  apply sum_congr rfl
  intro b _
  by_cases hb : test b <;> simp [hb]

theorem incidence_degrees_positive
    (data : β→I→Prop) (mark : β→Prop) (q : P→β→ℚ) (m : P→β→ℕ)
    (hm : ∀ p, ∑ b,m p b=k) (hmq : ∀ p b, (m p b:ℚ)=k*q p b) (θ : ℚ)
    (hθ : ∀ p i, probAbsent (q p) (fun b => data b i) *
      (∏ r : {r // r∈S.mask p i}, probAbsent (q r.val) mark)=θ)
    (hθlt : θ<1) (hk : 0<k) (p : P) (i : I)
    (hinj : Injective (S.edge data mark m (k:=k))) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧
      (∀ w, (Bipartite.leftNeighbors (incidence (S.edge data mark m (k:=k))) w).card=a) ∧
      (∀ x, (Bipartite.rightNeighbors (incidence (S.edge data mark m (k:=k))) x).card=b) := by
  classical
  obtain ⟨w,hw⟩ := tapeTypes_nonempty m hm
  let e : OutTape (k:=k) m := ⟨w,hw⟩
  let o : S.Coord k := ⟨p,i,⟨0,hk⟩,fun _ => ⟨0,hk⟩⟩
  let A := (S.edge data mark m e).card
  let B := (Bipartite.rightNeighbors (incidence (S.edge data mark m (k:=k))) o).card
  have hA (u : OutTape (k:=k) m) :=
    S.generator_card_formula data mark q m hmq θ hθ u
  have hB (x : S.Coord k) :=
    S.incidence_degree_formula data mark q m hmq θ hθ hinj x
  have heA : (A:ℚ) = (1-θ)*Fintype.card (S.Coord k) := hA e
  have heB : (B:ℚ) = (1-θ)*Fintype.card (OutTape (k:=k) m) := hB o
  have hCpos : (0:ℚ)<Fintype.card (S.Coord k) := by
    letI : Nonempty (S.Coord k) := ⟨o⟩
    exact_mod_cast Fintype.card_pos (α:=S.Coord k)
  have hEpos : (0:ℚ)<Fintype.card (OutTape (k:=k) m) := by
    letI : Nonempty (OutTape (k:=k) m) := ⟨e⟩
    exact_mod_cast Fintype.card_pos (α:=OutTape (k:=k) m)
  refine ⟨A,B,?_,?_,?_,?_⟩
  · exact_mod_cast (heA ▸ mul_pos (sub_pos.mpr hθlt) hCpos : (0:ℚ)<A)
  · exact_mod_cast (heB ▸ mul_pos (sub_pos.mpr hθlt) hEpos : (0:ℚ)<B)
  · intro u
    have he : Bipartite.leftNeighbors (incidence (S.edge data mark m (k:=k))) u =
        S.edge data mark m u := by
      ext x
      rw [Bipartite.mem_leftNeighbors]
      rfl
    rw [he]
    exact_mod_cast ((hA u).trans heA.symm)
  · intro x
    exact_mod_cast ((hB x).trans heB.symm)

#print axioms generator_card_formula
#print axioms incidence_degree_formula
#print axioms incidence_degrees_positive
end
end OSP.Frankl.ReadScheme
