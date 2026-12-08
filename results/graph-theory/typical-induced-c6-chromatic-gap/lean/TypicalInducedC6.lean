import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
set_option linter.unusedSectionVars false
namespace OSP.InducedC6

open Finset

abbrev Graph (V : Type) := V → V → Prop

structure Simple {V : Type} (G : Graph V) : Prop where
  symm : ∀ {x y}, G x y → G y x
  irr : ∀ x, ¬G x x

def Stable {V : Type} (G : Graph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ¬ G a b

def Clique {V : Type} (G : Graph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G a b

def NoTriangle {V : Type} (G : Graph V) : Prop :=
  ∀ a b c : V, ¬(G a b ∧ G a c ∧ G b c)

def NoFourCycle {V : Type} (G : Graph V) : Prop :=
  ∀ a b c d : V, a ≠ c → b ≠ d → ¬(G a b ∧ G a d ∧ G c b ∧ G c d)

def cy (i j : Fin 6) : Prop := (i.val+1)%6=j.val ∨ (j.val+1)%6=i.val

instance (i j : Fin 6) : Decidable (cy i j) := by unfold cy; infer_instance
instance (A : Finset (Fin 6)) : Decidable (Stable cy A) := by unfold Stable; infer_instance

def HasInducedC6 {V : Type} (G : Graph V) : Prop :=
  ∃ f : Fin 6 → V, Function.Injective f ∧ ∀ i j, G (f i) (f j) ↔ cy i j

def CertOn {V : Type} (G H : Graph V) (X Y : Finset V) : Prop :=
  Stable G X ∧ (∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → (G a b ↔ ¬H a b)) ∧
  NoTriangle H ∧ NoFourCycle H

def TriOutside (X : Finset (Fin 6)) (a b c : Fin 6) : Prop :=
  a ∉ X ∧ b ∉ X ∧ c ∉ X ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ¬ cy a b ∧ ¬ cy a c ∧ ¬ cy b c

def QuadOutside (X : Finset (Fin 6)) (a b c d : Fin 6) : Prop :=
  a ∉ X ∧ b ∉ X ∧ c ∉ X ∧ d ∉ X ∧
  a ≠ c ∧ b ≠ d ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧
  ¬cy a b ∧ ¬cy a d ∧ ¬cy c b ∧ ¬cy c d

instance (X : Finset (Fin 6)) (a b c : Fin 6) : Decidable (TriOutside X a b c) := by
  unfold TriOutside; infer_instance
instance (X : Finset (Fin 6)) (a b c d : Fin 6) : Decidable (QuadOutside X a b c d) := by
  unfold QuadOutside; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem small_cycle_check :
    ∀ X : Finset (Fin 6), Stable cy X →
      (∃ a b c, TriOutside X a b c) ∨ (∃ a b c d, QuadOutside X a b c d) := by
  decide

theorem certificate_excludes_cycle {V : Type} {G H : Graph V}
    {X Y : Finset V} (all : ∀ x : V, x∈X ∨ x∈Y) (hc : CertOn G H X Y) :
    ¬ HasInducedC6 G := by
  classical
  rintro ⟨f,hf,hInd⟩
  let A := Finset.univ.filter (fun i : Fin 6 => f i ∈ X)
  have hA : Stable cy A := by
    intro i hi j hj e
    exact hc.1 _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ((hInd i j).mpr e)
  have yMem : ∀ i ∉ A, f i ∈ Y := fun i hi =>
    (all (f i)).resolve_left (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
  have adj {i j : Fin 6} (hi : i∉A) (hj : j∉A) (hne : i≠j) (hcy : ¬cy i j) : H (f i) (f j) := by
    by_contra! hx
    exact hcy ((hInd _ _).mp ((hc.2.1 _ (yMem i hi) _ (yMem j hj) (fun h => hne (hf h))).mpr hx))
  rcases small_cycle_check A hA with ha|ha
  · obtain ⟨a,b,c,h⟩ := ha
    obtain ⟨ha,hb,hc',hab,hac,hbc,h₁,h₂,h₃⟩ := h
    exact hc.2.2.1 _ _ _ ⟨adj ha hb hab h₁,adj ha hc' hac h₂,adj hb hc' hbc h₃⟩
  · obtain ⟨a,b,c,d,h⟩ := ha
    obtain ⟨ha,hb,hc',hd,hac,hbd,hab,had,hcb,hcd,h₁,h₂,h₃,h₄⟩ := h
    exact hc.2.2.2 _ _ _ _ (fun h => hac (hf h)) (fun h => hbd (hf h))
      ⟨adj ha hb hab h₁,adj ha hd had h₂,adj hc' hb hcb h₃,adj hc' hd hcd h₄⟩

#print axioms certificate_excludes_cycle


def ColorOn {V : Type} (G : Graph V) (A : Finset V) (k : ℕ) (f : V → ℕ) : Prop :=
  (∀ x ∈ A, f x < k) ∧ (∀ x ∈ A, ∀ y ∈ A, G x y → f x ≠ f y)

def AlphaBound {V : Type} (H : Graph V) (Y : Finset V) (r : ℝ) : Prop :=
  ∀ A : Finset V, A ⊆ Y → Stable H A → (A.card : ℝ) ≤ r

lemma stable_color_slice {V : Type} [DecidableEq V] {G H : Graph V}
    {X Y A : Finset V} {k : ℕ} {f : V → ℕ} (hc : CertOn G H X Y)
    (hcolor : ColorOn G A k f) (i : ℕ) :
    ((A ∩ Y).filter fun a => f a=i).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := two_lt_card_iff.mp h
  have h₁ : ∀ p ∈ (A∩Y).filter (fun a => f a=i), ∀ q ∈ (A∩Y).filter (fun a => f a=i),
      p ≠ q → H p q := by
    intro p hp q hq hpq
    have ⟨hpA,hpY⟩ := mem_inter.mp (mem_filter.mp hp).1
    have ⟨hqA,hqY⟩ := mem_inter.mp (mem_filter.mp hq).1
    by_contra! hh
    have hg := (hc.2.1 p hpY q hqY hpq).mpr hh
    exact hcolor.2 p hpA q hqA hg ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  exact hc.2.2.1 a b c ⟨h₁ a ha b hb hab,h₁ a ha c hc' hac,h₁ b hb c hc' hbc⟩

theorem colors_lower {V : Type} [DecidableEq V] {G H : Graph V}
    {X Y A : Finset V} {k : ℕ} {f : V → ℕ} (hc : CertOn G H X Y)
    (hcolor : ColorOn G A k f) : (A∩Y).card ≤ 2*k := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.range k)
    (f:=f) (fun _ hx => mem_range.mpr (hcolor.1 _ (mem_inter.mp hx).1))]
  have hh := Finset.sum_le_sum (s := Finset.range k) (g := fun _ => (2 : ℕ))
    (fun i _ => stable_color_slice hc hcolor i)
  simpa [Nat.mul_comm] using hh

theorem cliques_upper {V : Type} [DecidableEq V] {G H : Graph V}
    {X Y A : Finset V} {r : ℝ} (all : ∀ a : V, a∈X ∨ a∈Y) (hc : CertOn G H X Y)
    (hs : Simple H) (hα : AlphaBound H Y r) (hcl : Clique G A) :
    (A.card : ℝ) ≤ 1+r := by
  classical
  have hAX : (A∩X).card ≤ 1 := by
    by_contra! h
    obtain ⟨p,q,hp,hq,hne⟩ := one_lt_card_iff.mp h
    exact hc.1 p (mem_inter.mp hp).2 q (mem_inter.mp hq).2
      (hcl p (mem_inter.mp hp).1 q (mem_inter.mp hq).1 hne)
  have hAY : (↑(A∩Y).card : ℝ) ≤ r := hα _ inter_subset_right (by
    intro p hp q hq hpq
    by_cases h : p=q
    · exact hs.irr p (h.symm ▸ hpq)
    · exact ((hc.2.1 p (mem_inter.mp hp).2 q (mem_inter.mp hq).2 h).mp
        (hcl p (mem_inter.mp hp).1 q (mem_inter.mp hq).1 h)) hpq)
  have hsub : A ⊆ (A∩X)∪(A∩Y) := by
    intro p hp
    exact mem_union.mpr ((all p).imp (fun h => mem_inter.mpr ⟨hp,h⟩)
      (fun h => mem_inter.mpr ⟨hp,h⟩))
  have hcard : A.card ≤ (A∩X).card +(A∩Y).card :=
    (card_le_card hsub).trans (card_union_le _ _)
  have hcR : (A.card : ℝ) ≤ (A∩X).card +(A∩Y).card := by exact_mod_cast hcard
  have hAXR : ((A∩X).card : ℝ) ≤ 1 := by exact_mod_cast hAX
  linarith

noncomputable def chromatic {n : ℕ} (G : Graph (Fin n)) (hG : Simple G)
    (A : Finset (Fin n)) : ℕ := by
  classical
  exact Nat.find (show ∃ k, ∃ f, ColorOn G A k f from ⟨n,Fin.val,
    fun x _ => x.isLt,fun x _ y _ h he => hG.irr x ((Fin.ext he).symm ▸ h)⟩)

noncomputable def omegaC {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) : ℕ := by
  classical
  exact (A.powerset.filter (Clique G ·)).sup Finset.card

lemma omegaC_attain {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) :
    ∃ B ⊆ A, Clique G B ∧ B.card = omegaC G A := by
  classical
  have h : (∅ : Finset (Fin n)) ∈ A.powerset.filter (Clique G ·)  := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Clique]⟩
  obtain ⟨B,hB,he⟩ := exists_mem_eq_sup (s:=A.powerset.filter (Clique G ·)) ⟨∅,h⟩ Finset.card
  exact ⟨B,mem_powerset.mp (mem_filter.mp hB).1,(mem_filter.mp hB).2,he.symm⟩

theorem deterministic_gap {n : ℕ} {G H : Graph (Fin n)} (hG : Simple G) (hH : Simple H)
    {X Y : Finset (Fin n)} (all : ∀ x, x∈X ∨ x∈Y) (hc : CertOn G H X Y)
    (hα : AlphaBound H Y (7*(Y.card : ℝ)/20)) (Z : Finset (Fin n)) :
    ((Y.card : ℝ) - Z.card)/2 ≤ chromatic G hG (univ \ Z) ∧
      (omegaC G (univ \ Z) : ℝ) ≤ 7*(Y.card : ℝ)/20+1 := by
  classical
  obtain ⟨f,hf⟩ := Nat.find_spec (show ∃ k, ∃ f, ColorOn G (univ \ Z) k f from
    ⟨n,Fin.val,fun x _ => x.isLt,fun x _ y _ h he => hG.irr x ((Fin.ext he).symm ▸ h)⟩)
  have hk := colors_lower hc hf
  change ((univ \ Z) ∩ Y).card ≤ 2*chromatic G hG (univ \ Z) at hk
  have he : (univ \ Z) ∩ Y = Y \ Z := by ext x; simp; aesop
  rw [he,card_sdiff] at hk
  have hcard := card_le_card (show Z∩Y ⊆ Z from inter_subset_left)
  have hlN : Y.card ≤ 2*chromatic G hG (univ \ Z)+Z.card := by omega
  have hlR : (Y.card : ℝ) ≤ 2*(chromatic G hG (univ \ Z) : ℝ)+Z.card := by exact_mod_cast hlN
  obtain ⟨B,_,hB,heq⟩ := omegaC_attain G (univ \ Z)
  have hu := cliques_upper all hc hH hα hB
  rw [heq] at hu
  exact ⟨by linarith,by linarith⟩

#print axioms deterministic_gap


def RobustGap {n : ℕ} (G : Graph (Fin n)) (hs : Simple G) (eta : ℝ) : Prop :=
  (1/4-eta)*(n:ℝ) ≤ chromatic G hs univ ∧
  (omegaC G univ : ℝ) ≤ (7/40+eta)*(n:ℝ) ∧
  ∀ Z : Finset (Fin n), (Z.card : ℝ) ≤ n/8 →
   (1/80-eta)*(n:ℝ) ≤ (chromatic G hs (univ \ Z) : ℝ)-omegaC G (univ \ Z)

theorem balanced_certificate_gap {n : ℕ} {G H : Graph (Fin n)} (hG : Simple G) (hH : Simple H)
    {X Y : Finset (Fin n)} (all : ∀ x, x∈X ∨ x∈Y) (hc : CertOn G H X Y)
    (hα : AlphaBound H Y (7*(Y.card : ℝ)/20))
    {eta : ℝ} (hn : 2 ≤ eta*(n:ℝ))
    (hbal : |(Y.card:ℝ) - (n:ℝ)/2| ≤ eta*(n:ℝ)) :
    RobustGap G hG eta := by
  have hbr := abs_le.mp hbal
  have h₀ : ((Y.card : ℝ))/2 ≤ chromatic G hG univ := by
    simpa using (deterministic_gap hG hH all hc hα ∅).1
  have h₁ : (omegaC G univ : ℝ) ≤ 7*(Y.card : ℝ)/20+1 := by
    simpa using (deterministic_gap hG hH all hc hα ∅).2
  refine ⟨by nlinarith,by nlinarith,?_⟩
  intro Z hZ
  obtain ⟨hlo,hup⟩ := deterministic_gap hG hH all hc hα Z
  nlinarith

#print axioms balanced_certificate_gap

section Support
variable {V : Type} [Fintype V] [DecidableEq V]

structure SmallParts (C D : Graph V) where
  kept : V → Finset V
  cell : V → V → Finset V
  inside : ∀ u x, x∈kept u → C u x
  self_mem : ∀ u x, x∈kept u → x∈cell u x
  part_inside : ∀ u x, x∈kept u → cell u x ⊆ kept u
  coherent : ∀ u x y, x∈kept u → y∈cell u x → cell u y = cell u x
  same_of_D : ∀ u x y, x∈kept u → y∈kept u → D x y → y∈cell u x

noncomputable def weight {C D : Graph V} (P : SmallParts C D) (u x : V) : ℝ :=
  if x∈P.kept u then (Real.sqrt ((P.cell u x).card : ℝ))⁻¹ else 0

lemma weight_bounds {C D : Graph V} (P : SmallParts C D) (u x : V) :
    0 ≤ weight P u x ∧ weight P u x ≤ 1 := by
  by_cases h : x∈P.kept u
  · rw [weight,if_pos h]
    have hc : (1:ℝ) ≤ (P.cell u x).card := by
      exact_mod_cast (card_pos.mpr ⟨x,P.self_mem u x h⟩)
    have hs : 1 ≤ √((P.cell u x).card : ℝ) := by simpa using Real.sqrt_le_sqrt hc
    exact ⟨by positivity,inv_le_one_of_one_le₀ hs⟩
  · simp [weight,h]

noncomputable def inner {C D : Graph V} (P : SmallParts C D) (u v : V) : ℝ :=
  ∑ x : V, weight P u x * weight P v x

noncomputable def overlap (C : Graph V) (u v : V) : Finset V := by
  classical
  exact univ.filter (fun x => C u x ∧ C v x)

noncomputable def marked (C D : Graph V) (u v : V) : Finset (V × V) := by
  classical
  exact ((overlap C u v).product (overlap C u v)).filter (fun q => q.1≠q.2 ∧ ¬D q.1 q.2)

lemma inner_overlap {C D : Graph V} (P : SmallParts C D) (u v : V) :
    inner P u v ≤ (overlap C u v).card := by
  classical
  unfold inner
  rw [← Finset.sum_filter_add_sum_filter_not (s:=univ) (p:= fun x => C u x ∧ C v x)]
  have zero : (∑ x ∈ univ.filter (fun x => ¬(C u x ∧ C v x)),
      weight P u x * weight P v x) = 0 := by
    apply sum_eq_zero
    intro x hx
    by_cases hu : x∈P.kept u
    · have hv : x∉P.kept v := fun hv => (mem_filter.mp hx).2 ⟨P.inside u x hu,P.inside v x hv⟩
      simp [weight,hv]
    · simp [weight,hu]
  rw [zero,add_zero]
  calc
    _ ≤ ∑ _ ∈ univ.filter (fun x => C u x ∧ C v x), (1 : ℝ) := by
      apply sum_le_sum
      intro x _
      exact mul_le_one₀ (weight_bounds P u x).2 (weight_bounds P v x).1 (weight_bounds P v x).2
    _ = _ := by simp [overlap]

theorem inner_marked {C D : Graph V} (P : SmallParts C D) (u v : V) :
    inner P u v ≤ 1+(marked C D u v).card := by
  classical
  let R := P.kept u ∩ P.kept v
  have restrict : inner P u v = ∑ y ∈ R, weight P u y * weight P v y := by
    unfold inner
    symm
    apply sum_subset (subset_univ _)
    intro y _ hy
    change y ∉ P.kept u ∩ P.kept v at hy
    simp only [mem_inter,not_and_or] at hy
    rcases hy with hy|hy <;> simp [weight,hy]
  by_cases hR : R.Nonempty
  · obtain ⟨x,hx⟩ := hR
    let S := P.cell u x ∩ P.cell v x
    have hxu := (mem_inter.mp hx).1
    have hxv := (mem_inter.mp hx).2
    have hxs : x∈S := mem_inter.mpr ⟨P.self_mem u x hxu,P.self_mem v x hxv⟩
    have hsub : S ⊆ R := fun y hy => mem_inter.mpr
      ⟨P.part_inside u x hxu (mem_inter.mp hy).1,P.part_inside v x hxv (mem_inter.mp hy).2⟩
    have hS : (∑ y ∈ S, weight P u y * weight P v y) ≤ 1 := by
      let m := ((P.cell u x).card : ℝ)
      let n := ((P.cell v x).card : ℝ)
      let t := (S.card : ℝ)
      have hm : 0<m := by dsimp [m]; exact_mod_cast (card_pos.mpr ⟨x,P.self_mem u x hxu⟩)
      have hn : 0<n := by dsimp [n]; exact_mod_cast (card_pos.mpr ⟨x,P.self_mem v x hxv⟩)
      have htm : t≤m := by dsimp [t,m,S]; exact_mod_cast (card_le_card (inter_subset_left : P.cell u x ∩ P.cell v x ⊆ P.cell u x))
      have htn : t≤n := by dsimp [t,n,S]; exact_mod_cast (card_le_card (inter_subset_right : P.cell u x ∩ P.cell v x ⊆ P.cell v x))
      have ht : 0≤t := by dsimp [t]; positivity
      have htSq : t*t≤m*n := mul_le_mul htm htn ht hm.le
      have htS := Real.sqrt_le_sqrt htSq
      rw [Real.sqrt_mul_self ht,Real.sqrt_mul hm.le] at htS
      have heq : (∑ y ∈ S, weight P u y * weight P v y) = t/(√m*√n) := by
        calc
          _ = ∑ _ ∈ S, (√m)⁻¹*(√n)⁻¹ := by
            apply sum_congr rfl
            intro y hy
            simp only [m,n,weight, if_pos (mem_inter.mp (hsub hy)).1, if_pos (mem_inter.mp (hsub hy)).2,
              P.coherent u x y hxu (mem_inter.mp hy).1,P.coherent v x y hxv (mem_inter.mp hy).2]
          _ = _ := by simp [t,div_eq_mul_inv,mul_comm,mul_left_comm]
      rw [heq]
      exact (div_le_one (by positivity)).mpr htS
    have hRsub : (R \ S).card ≤ (marked C D u v).card := by
      let inj : V → V × V := fun y => (x,y)
      rw [← Finset.card_image_of_injective _ (show Function.Injective inj from fun _ _ h => congrArg Prod.snd h)]
      apply card_le_card
      intro q hq
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
      have hyR := (mem_sdiff.mp hy).1
      have hyS := (mem_sdiff.mp hy).2
      have hyu := (mem_inter.mp hyR).1
      have hyv := (mem_inter.mp hyR).2
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩
      · exact mem_filter.mpr ⟨mem_univ _,P.inside u x hxu,P.inside v x hxv⟩
      · exact mem_filter.mpr ⟨mem_univ _,P.inside u y hyu,P.inside v y hyv⟩
      · exact ⟨fun (h : x=y) => hyS (h ▸ hxs),fun hd =>
          hyS (mem_inter.mpr ⟨P.same_of_D u x y hxu hyu hd,P.same_of_D v x y hxv hyv hd⟩)⟩
    have huv : (∑ y ∈ R \ S, weight P u y*weight P v y) ≤ (marked C D u v).card := by
      have hh := Finset.sum_le_sum (s:=R \ S) (g:=fun _ => (1:ℝ))
        (fun y _ => mul_le_one₀ (weight_bounds P u y).2 (weight_bounds P v y).1 (weight_bounds P v y).2)
      simp only [sum_const,nsmul_eq_mul,mul_one] at hh
      exact hh.trans (by exact_mod_cast hRsub)
    rw [restrict,← sum_sdiff hsub]
    linarith
  · rw [restrict,not_nonempty_iff_eq_empty.mp hR,sum_empty]
    positivity

#print axioms inner_marked
end Support




section Charge
variable {V : Type} [Fintype V] [DecidableEq V]
noncomputable def neigh (G : Graph V) (x : V) : Finset V := by
  classical exact univ.filter (G x)

noncomputable def diag {V : Type} [Fintype V] [DecidableEq V] (C D : Graph V) (u v : V) : ℕ := by
  classical
  exact if D u v then (overlap C u v).card else 0

noncomputable def errorPairs {V : Type} [Fintype V] [DecidableEq V] (C D : Graph V) (u v : V) : ℕ := by
  classical
  exact if u=v then (neigh C u).card else if ¬D u v then (marked C D u v).card else 0

lemma triple_sum_rotate {ι : Type} [Fintype ι] {R : Type} [AddCommMonoid R] (f : ι → ι → ι → R) :
    (∑ i : ι, ∑ j : ι, ∑ k : ι, f i j k) = ∑ k : ι, ∑ i : ι, ∑ j : ι, f i j k := by
  calc
    _ = ∑ i : ι, ∑ k : ι, ∑ j : ι, f i j k := by
      apply sum_congr rfl
      intro i _
      exact sum_comm
    _ = _ := sum_comm

lemma ordered_diag_bound {C D : Graph V} (Csim : Simple C) {r : ℕ}
    (hD : ∀ x, (neigh D x).card ≤ r) :
    (∑ u : V, ∑ v : V, diag C D u v) ≤ r*(∑ x : V, (neigh C x).card) := by
  classical
  let Z := fun u v x => if C u x ∧ C v x ∧ D u v then (1:ℕ) else 0
  have he : ∀ u v, diag C D u v = ∑ x : V, Z u v x := by
    intro u v
    dsimp only [Z,diag,overlap]
    by_cases h : D u v
    · rw [if_pos h,card_filter]
      simp only [h,and_true]
    · simp only [h,if_false,and_false,sum_const_zero]
  calc
    _ = ∑ x : V, ∑ u : V, ∑ v : V, Z u v x := by simp only [he]; exact triple_sum_rotate Z
    _ ≤ ∑ x : V, r*(neigh C x).card := by
      apply sum_le_sum
      intro x _
      have hloc : ∀ u, (∑ v : V, Z u v x) ≤ if C x u then r else 0 := by
        intro u
        by_cases h : C x u
        · rw [if_pos h]
          apply le_trans _ (hD u)
          calc
            _ ≤ ∑ v : V, if D u v then (1:ℕ) else 0 := by
              apply sum_le_sum
              intro v _
              dsimp [Z]
              by_cases h' : D u v
              · simp only [h',if_true]
                split <;> decide
              · simp only [h',and_false,if_false,le_refl]
            _ = _ := by rw [neigh,card_filter]
        · rw [if_neg h]
          apply le_of_eq
          apply sum_eq_zero
          intro v _
          simp [Z,show ¬C u x from fun hh => h (Csim.symm hh)]
      calc
        _ ≤ ∑ u : V, if C x u then r else 0 := sum_le_sum (fun u _ => hloc u)
        _ = _ := by
          rw [← sum_filter, sum_const,nsmul_eq_mul,mul_comm]
          rfl
    _ = _ := by rw [mul_sum]

lemma error_count {C D : Graph V} [∀ x y, Decidable (D x y)] {Q : ℕ}
    (hQ : ∑ u : V, ∑ v ∈ (univ.erase u).filter (fun v => ¬D u v),
        (marked C D u v).card ≤ Q) :
    (∑ u : V, ∑ v : V, errorPairs C D u v) ≤ (∑ x : V, (neigh C x).card)+Q := by
  classical
  have hloc : ∀ u, (∑ v : V, errorPairs C D u v) =
      (neigh C u).card + ∑ v ∈ (univ.erase u).filter (fun v => ¬D u v), (marked C D u v).card := by
    intro u
    rw [← sum_erase_add _ _ (mem_univ u),sum_filter, add_comm]
    simp only [errorPairs]
    congr 1
    apply sum_congr rfl
    intro v hv
    by_cases ht : D u v <;> simp [Ne.symm (mem_erase.mp hv).1,ht]
  simp only [hloc,sum_add_distrib]
  exact Nat.add_le_add_left hQ _

#print axioms ordered_diag_bound
#print axioms error_count

lemma inner_pair_bound {C D : Graph V} (P : SmallParts C D) (u v : V) :
    inner P u v ≤ 1 + (diag C D u v : ℝ) + (errorPairs C D u v : ℝ) := by
  classical
  by_cases hu : u=v
  · subst v
    have he : overlap C u u = neigh C u := by ext; simp [overlap,neigh]
    have h := inner_overlap P u u
    rw [he] at h
    have hx : (0:ℝ)≤ (diag C D u u : ℝ) := Nat.cast_nonneg _
    simpa [errorPairs] using (show inner P u u ≤ 1+(diag C D u u : ℝ)+(neigh C u).card by linarith)
  · by_cases hd : D u v
    · simp only [diag,errorPairs,if_pos hd,if_neg hu,if_neg (not_not_intro hd),Nat.cast_zero,add_zero]
      linarith [inner_overlap P u v]
    · simp only [diag,errorPairs,if_neg hd,if_neg hu,if_pos hd,Nat.cast_zero,add_zero]
      exact inner_marked P u v

lemma sum_support_sq {C D : Graph V} (P : SmallParts C D) (T : Finset V) :
    (∑ x : V, (∑ u ∈ T, weight P u x)^2) = ∑ u ∈ T, ∑ v ∈ T, inner P u v := by
  simp only [pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  unfold inner
  simp only [mul_comm]

lemma nested_sum_mono (m : V → V → ℕ) (T : Finset V) :
    (∑ u ∈ T, ∑ v ∈ T, m u v) ≤ ∑ u : V, ∑ v : V, m u v := by
  apply (sum_le_sum (fun u _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))).trans
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem support_refined_bound {C D : Graph V} (Csim : Simple C) (P : SmallParts C D)
    [∀ x y, Decidable (D x y)] {r Q : ℕ}
    (hD : ∀ x, (neigh D x).card ≤ r)
    (hQ : ∑ u : V, ∑ v ∈ (univ.erase u).filter (fun v => ¬D u v),
      (marked C D u v).card ≤ Q) (T W : Finset V)
    (hW : ∀ u ∈ T, P.kept u ⊆ W) :
    (∑ u ∈ T, ∑ x : V, weight P u x) ≤
      √((T.card : ℝ)^2 + (((r+1)*(∑ x : V, (neigh C x).card)+Q : ℕ) : ℝ)) * √(W.card : ℝ) := by
  classical
  let f := fun x => ∑ u ∈ T, weight P u x
  let K := ((T.card : ℝ)^2 + (((r+1)*(∑ x : V, (neigh C x).card)+Q : ℕ) : ℝ))
  have hsumfin : (∑ u ∈ T, ∑ v ∈ T, inner P u v) ≤
      (T.card : ℝ)^2 + ((∑ u ∈ T, ∑ v ∈ T, diag C D u v : ℕ) : ℝ) +
        (∑ u ∈ T, ∑ v ∈ T, errorPairs C D u v : ℕ) := by
    have hh : (∑ u ∈ T, ∑ v ∈ T, inner P u v) ≤
        ∑ u ∈ T, ∑ v ∈ T, (1 + (diag C D u v : ℝ) + (errorPairs C D u v : ℝ)) :=
      sum_le_sum (fun u _ => sum_le_sum (fun v _ => inner_pair_bound P u v))
    push_cast
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← pow_two] using hh
  have hsum1 := (nested_sum_mono (diag C D) T).trans (ordered_diag_bound Csim hD)
  have hsum2 := (nested_sum_mono (errorPairs C D) T).trans (error_count hQ)
  have hsm := Nat.add_le_add hsum1 hsum2
  have hsumNat : (∑ u ∈ T, ∑ v ∈ T, diag C D u v) +
      (∑ u ∈ T, ∑ v ∈ T, errorPairs C D u v) ≤ (r+1)*(∑ x : V, (neigh C x).card)+Q := by
    simpa only [add_mul,one_mul,add_assoc] using hsm
  have hsumR :
      ((∑ u ∈ T, ∑ v ∈ T, diag C D u v : ℕ) : ℝ) +
      (∑ u ∈ T, ∑ v ∈ T, errorPairs C D u v : ℕ) ≤
      (((r+1)*(∑ x : V, (neigh C x).card)+Q : ℕ) : ℝ) := by exact_mod_cast hsumNat
  have hsf : (∑ x : V, (f x)^2) ≤ K := by
    dsimp [f,K]
    rw [sum_support_sq]
    linarith
  have hsW : (∑ x ∈ W, (f x)^2) ≤ K :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans hsf
  have hs : (∑ x ∈ W, f x)^2 ≤ (W.card : ℝ) * ∑ x ∈ W, (f x)^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq W (fun _ => (1:ℝ)) f
    simpa [mul_comm] using h
  have hL : (∑ u ∈ T, ∑ x : V, weight P u x) = ∑ x ∈ W, f x := by
    rw [sum_comm]
    symm
    apply sum_subset (subset_univ _)
    intro x _ hx
    apply sum_eq_zero
    intro u hu
    simp [weight,show x∉P.kept u from fun h => hx (hW u hu h)]
  have hnon : (0:ℝ) ≤ ∑ x ∈ W, f x := sum_nonneg (fun i _ => sum_nonneg (fun j _ => (weight_bounds P j i).1))
  rw [hL]
  have h := Real.sqrt_le_sqrt (hs.trans (mul_le_mul_of_nonneg_left hsW (by positivity)))
  rw [Real.sqrt_sq_eq_abs,abs_of_nonneg hnon,Real.sqrt_mul (by positivity),mul_comm] at h
  exact h

#print axioms support_refined_bound


theorem prescribed_independent_finite {m : ℕ} {C D : Graph (Fin m)} (Csim : Simple C)
    (P : SmallParts C D) [∀ x y, Decidable (D x y)] {r Q : ℕ}
    (hD : ∀ x, (neigh D x).card ≤ r)
    (hQ : ∑ u : Fin m, ∑ v ∈ (univ.erase u).filter (fun v => ¬D u v),
      (marked C D u v).card ≤ Q)
    (A : Finset (Fin m)) (indep : Stable C A) :
    let E := (((r+1)*(∑ x : Fin m, (neigh C x).card)+Q : ℕ) : ℝ)
    (∑ u : Fin m, ∑ x : Fin m, weight P u x) ≤
      (A.card : ℝ)*√(m-A.card) + (m-A.card)*√m + 2 * √E * √m := by
  classical
  dsimp only
  let E : ℝ := (((r+1)*(∑ x : Fin m, (neigh C x).card)+Q : ℕ) : ℝ)
  let B : Finset (Fin m) := univ \ A
  have he : 0≤E := by dsimp [E]; positivity
  have hb : B.card = m-A.card := by
    dsimp [B]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have hca : A.card ≤ m := by
    exact (card_le_univ A).trans_eq (Fintype.card_fin m)
  have hab : (B.card : ℝ) = m-A.card := by rw [hb,Nat.cast_sub hca]
  have hW : ∀ u ∈ A, P.kept u ⊆ B := by
    intro u hu x hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => indep u hu x h (P.inside u x hx)⟩
  have ha := support_refined_bound Csim P hD hQ A B hW
  have hb' := support_refined_bound Csim P hD hQ B univ (fun _ _ => subset_univ _)
  have sqr (t : ℝ) (ht : 0≤t) : √(t^2+E) ≤ t+√E := by
    have ht' := Real.sqrt_nonneg E
    have hh : t^2+E ≤ (t+√E)^2 := by
      nlinarith [Real.sq_sqrt he,mul_nonneg ht ht']
    exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq (add_nonneg ht ht'))
  change _ ≤ √((A.card : ℝ)^2+E)*√(B.card : ℝ) at ha
  have ha' := ha.trans (mul_le_mul_of_nonneg_right (sqr (A.card : ℝ) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
  change _ ≤ √((B.card : ℝ)^2+E)*√((univ : Finset (Fin m)).card : ℝ) at hb'
  have hb'' := hb'.trans (mul_le_mul_of_nonneg_right (sqr (B.card : ℝ) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
  have hsum : (∑ u : Fin m, ∑ x : Fin m, weight P u x) =
      (∑ u ∈ A, ∑ x : Fin m, weight P u x) + ∑ u ∈ B, ∑ x : Fin m, weight P u x := by
    rw [← sum_sdiff (subset_univ A),add_comm]
  have hm := Real.sqrt_le_sqrt (show (B.card : ℝ) ≤ m by
    exact_mod_cast (card_le_univ B).trans_eq (Fintype.card_fin m))
  rw [hsum]
  rw [card_univ,Fintype.card_fin] at hb''
  have hnorm := mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg E)
  rw [hab] at ha' hb'' hnorm
  change _ ≤ _ + _ + 2*√E*√(m:ℝ)
  nlinarith only [ha',hb'',hnorm]

#print axioms prescribed_independent_finite


noncomputable def pressureCoeff (a : ℝ) : ℝ := (a*√(1-a)+1-a)/2

lemma pressureCoeff_decr {a b : ℝ} (ha : 0≤a) (hab : a≤b) (_hb : b≤1) :
    pressureCoeff b ≤ pressureCoeff a := by
  have h₀ : √(1-a)≤1 := by simpa using Real.sqrt_le_sqrt (show 1-a≤1 by linarith)
  have h₁ : √(1-b)≤√(1-a) := Real.sqrt_le_sqrt (by linarith)
  have hm := mul_le_mul hab (show 1-√(1-a)≤1-√(1-b) by linarith)
      (show 0≤1-√(1-a) by linarith) (ha.trans hab)
  dsimp [pressureCoeff]
  nlinarith

lemma pressure_is_small {a : ℝ} (h₀ : (7/20:ℝ) ≤ a) (h₁ : a≤1) :
    pressureCoeff a ≤ 18649/40000 := by
  have h := pressureCoeff_decr (by norm_num : (0:ℝ)≤7/20) h₀ h₁
  have h' : √(13/20:ℝ) ≤ 807/1000 := by
    have hh := Real.sqrt_le_sqrt (show (13/20:ℝ) ≤ (807/1000:ℝ)^2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 807/1000)] at hh
  apply h.trans
  unfold pressureCoeff
  rw [show (1-(7/20:ℝ))=13/20 by norm_num]
  linarith

#print axioms pressure_is_small


lemma normalized_prescribed_coeff {m A : ℝ} (hm : 0 < m) (_hA : A ≤ m) :
   (A*√(m-A)+(m-A)*√m)/2 = pressureCoeff (A/m)*(m*√m) := by
  have hh : √(m-A)=√m*√(1-A/m) := by
    rw [← Real.sqrt_mul hm.le]
    congr 1
    field_simp
  unfold pressureCoeff
  rw [hh]
  field_simp
  ring

#print axioms normalized_prescribed_coeff

end Charge


section Counting

abbrev Code (V : Type) := V → V → Bool

def graph {V : Type} (c : Code V) : Graph V := fun x y => c x y = true

noncomputable def finiteGraphs (V : Type) [Fintype V] [DecidableEq V] (P : Code V → Prop) : Finset (Code V) := by
  classical
  exact univ.filter P

noncomputable def gCount (m : ℕ) (P : Code (Fin m) → Prop) : ℕ :=
  (finiteGraphs (Fin m) P).card

def shortGirth {V : Type} (c : Code V) : Prop :=
  Simple (graph c) ∧ NoTriangle (graph c) ∧ NoFourCycle (graph c)

def noInducedSix {V : Type} (c : Code V) : Prop :=
  Simple (graph c) ∧ ¬ HasInducedC6 (graph c)

def noFour {V : Type} (c : Code V) : Prop :=
  Simple (graph c) ∧ NoFourCycle (graph c)

lemma count_mono {m : ℕ} {P Q : Code (Fin m) → Prop} (h : ∀ c, P c → Q c) :
    gCount m P ≤ gCount m Q := by
  classical
  apply card_le_card
  intro c hc
  exact mem_filter.mpr ⟨mem_univ _,h c (mem_filter.mp hc).2⟩

abbrev SplitData (a b : ℕ) := Code (Fin b) × (Fin a → Fin b → Bool)

def assemble {a b : ℕ} (t : SplitData a b) : Code (Fin a ⊕ Fin b)
  | .inl _, .inl _ => false
  | .inr j, .inl i => t.2 i j
  | .inl i, .inr j => t.2 i j
  | .inr i, .inr j => if i=j then false else !(t.1 i j)

lemma assemble_inj {a b : ℕ} {s t : SplitData a b}
    (hs : Simple (graph s.1)) (ht : Simple (graph t.1))
    (he : assemble s = assemble t) : s=t := by
  apply Prod.ext
  · funext i j
    by_cases hij : i=j
    · subst j
      have h₁ := hs.irr i
      have h₂ := ht.irr i
      change s.1 i i ≠ true at h₁
      change t.1 i i ≠ true at h₂
      cases hi : s.1 i i <;> cases hj : t.1 i i <;> simp_all
    · have hh := congrFun (congrFun he (.inr i)) (.inr j)
      simp [assemble,hij] at hh
      exact hh
  · funext i j
    exact congrFun (congrFun he (.inl i)) (.inr j)

lemma assembly_certificate {a b : ℕ} (t : SplitData a b)
    (ht : shortGirth t.1) : noInducedSix (assemble t) := by
  classical
  let h : Graph (Fin a ⊕ Fin b) := graph fun x y =>
    match x,y with | .inr i,.inr j => t.1 i j | _,_ => false
  let X : Finset (Fin a ⊕ Fin b) := (univ : Finset (Fin a)).map Function.Embedding.inl
  let Y : Finset (Fin a ⊕ Fin b) := (univ : Finset (Fin b)).map Function.Embedding.inr
  have all : ∀ x, x ∈ X ∨ x ∈ Y := by rintro (x|x) <;> simp [X,Y]
  have hX : ∀ x ∈ X, ∃ i : Fin a, x=.inl i := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact ⟨i,rfl⟩
  have hY : ∀ x ∈ Y, ∃ i : Fin b, x=.inr i := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact ⟨i,rfl⟩
  have hcert : CertOn (graph (assemble t)) h X Y := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx y hy
      obtain ⟨i,rfl⟩ := hX x hx
      obtain ⟨j,rfl⟩ := hX y hy
      simp [graph,assemble]
    · intro x hx y hy hne
      obtain ⟨i,rfl⟩ := hY x hx
      obtain ⟨j,rfl⟩ := hY y hy
      have hh : i≠j := fun h => hne (congrArg Sum.inr h)
      cases hb : t.1 i j <;> simp [graph,assemble,h,hh,hb]
    · intro x y z
      rcases x with i|i <;> rcases y with j|j <;> rcases z with k|k <;> simp [h,graph]
      intro hij hik
      cases hh : t.1 j k <;> simp_all
      exact ht.2.1 i j k ⟨hij,hik,hh⟩
    · intro x y z w
      rcases x with i|i <;> rcases y with j|j <;> rcases z with k|k <;> rcases w with l|l <;>
        simp [h,graph]
      intro h₁ h₂ h₃ h₄ h₅
      cases hh : t.1 k l <;> simp_all
      exact ht.2.2 i j k l h₁ h₂ ⟨h₃,h₄,h₅,hh⟩
  refine ⟨⟨?_,?_⟩,certificate_excludes_cycle all hcert⟩
  · rintro (x|x) (y|y) hs <;> simp [graph,assemble] at hs ⊢
    all_goals try exact hs
    refine ⟨Ne.symm hs.1,?_⟩
    cases hxy : t.1 y x
    · rfl
    · exact False.elim (Bool.false_ne_true (hs.2.symm.trans (ht.1.symm hxy)))
  · rintro (x|x) <;> simp [graph,assemble]

theorem lower_total_split {a b : ℕ} :
    gCount b shortGirth * 2^(a*b) ≤ gCount (a+b) noInducedSix := by
  classical
  let source := (finiteGraphs (Fin b) shortGirth).product
      (univ : Finset (Fin a → Fin b → Bool))
  let e : (Fin a ⊕ Fin b) ≃ Fin (a+b) := finSumFinEquiv
  let f : SplitData a b → Code (Fin (a+b)) := fun tf i j => assemble tf (e.symm i) (e.symm j)
  have hfi : Set.InjOn f (source : Set (SplitData a b)) := by
    intro s hs t ht he
    have hs' := ((mem_filter.mp (mem_product.mp hs).1).2 : shortGirth s.1)
    have ht' := ((mem_filter.mp (mem_product.mp ht).1).2 : shortGirth t.1)
    apply assemble_inj hs'.1 ht'.1
    funext x y
    have hh := congrFun (congrFun he (e x)) (e y)
    simpa [f] using hh
  have hsub : source.image f ⊆ finiteGraphs (Fin (a+b)) noInducedSix := by
    intro g hg
    obtain ⟨tf,htf,rfl⟩ := mem_image.mp hg
    have h := assembly_certificate tf (mem_filter.mp (mem_product.mp htf).1).2
    refine mem_filter.mpr ⟨mem_univ _,⟨⟨h.1.symm,fun i => h.1.irr (e.symm i)⟩,?_⟩⟩
    rintro ⟨g,hg,heq⟩
    exact h.2 ⟨e.symm ∘ g,e.symm.injective.comp hg,heq⟩
  have h := card_le_card hsub
  rw [card_image_of_injOn hfi] at h
  dsimp [source] at h
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_bool,← pow_mul,mul_comm b a] at h
  exact h

#print axioms assembly_certificate
#print axioms lower_total_split

noncomputable section
local instance finiteLabelEquiv (a b n : ℕ) : Fintype ((Fin a ⊕ Fin b) ≃ Fin n) := by
  classical
  let : Finite ((Fin a ⊕ Fin b) ≃ Fin n) := Finite.of_injective
    (fun e : (Fin a ⊕ Fin b) ≃ Fin n => e.toFun)
    (fun _ _ h => DFunLike.coe_injective h)
  exact Fintype.ofFinite _

def Readjusted {a b n : ℕ} (e : (Fin a ⊕ Fin b) ≃ Fin n)
    (t : SplitData a b) : Code (Fin n) := fun u v => assemble t (e.symm u) (e.symm v)

noncomputable def splitFamily (a b n : ℕ) (P : Code (Fin b) → Prop) :
    Finset (Code (Fin n)) := by
  classical
  let data := (finiteGraphs (Fin b) P).product (univ : Finset (Fin a → Fin b → Bool))
  exact ((univ : Finset ((Fin a ⊕ Fin b) ≃ Fin n)).product data).image
    (fun q => Readjusted q.1 q.2)

theorem split_family_card {a b n : ℕ} (hab : a+b=n) (P : Code (Fin b) → Prop) :
    (splitFamily a b n P).card ≤ n^n*(gCount b P*2^(a*b)) := by
  classical
  let data := (finiteGraphs (Fin b) P).product (univ : Finset (Fin a → Fin b → Bool))
  have hdata : data.card = gCount b P*2^(a*b) := by
    dsimp only [data,gCount]
    calc
      _ = (finiteGraphs (Fin b) P).card * (univ : Finset (Fin a → Fin b → Bool)).card := card_product _ _
      _ = _ := by rw [card_univ,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool,← pow_mul,mul_comm b a]
  have hn : Fintype.card ((Fin a ⊕ Fin b) ≃ Fin n) ≤ n^n := by
    have hi : Function.Injective (fun e : (Fin a ⊕ Fin b) ≃ Fin n => e.toFun) := fun _ _ h => DFunLike.coe_injective h
    have h := Fintype.card_le_of_injective _ hi
    rwa [Fintype.card_fun,Fintype.card_fin,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,hab] at h
  have h := Finset.card_image_le (s := (univ : Finset ((Fin a ⊕ Fin b) ≃ Fin n)).product data)
    (f := fun q => Readjusted q.1 q.2)
  change (splitFamily a b n P).card ≤ _ at h
  calc
    _ ≤ _ := h
    _ = Fintype.card ((Fin a ⊕ Fin b) ≃ Fin n) * (gCount b P * 2^(a*b)) := by
      rw [show ((univ : Finset ((Fin a ⊕ Fin b) ≃ Fin n)).product data).card =
        (univ : Finset ((Fin a ⊕ Fin b) ≃ Fin n)).card * data.card from card_product _ _,card_univ,hdata]
    _ ≤ _ := Nat.mul_le_mul_right _ hn

#print axioms split_family_card


def EdgesIndependent {m : ℕ} (A : Finset (Fin m)) (c : Code (Fin m)) : Prop :=
  Stable (graph c) A

def HighIndependence {m : ℕ} (c : Code (Fin m)) : Prop :=
  ∃ A : Finset (Fin m), Stable (graph c) A ∧ 7*m ≤ 20*A.card

lemma high_independent_witness {m : ℕ} {c : Code (Fin m)} :
    ¬ HighIndependence c → AlphaBound (graph c) univ (7*(m:ℝ)/20) := by
  intro h A _ hs
  have hN : 20*A.card < 7*m := lt_of_not_ge (fun hd => h ⟨A,hs,hd⟩)
  have hR : (20:ℝ)*A.card < 7*(m:ℝ) := by exact_mod_cast hN
  linarith

def RobustEvent {n : ℕ} (η : ℝ) (G : Code (Fin n)) : Prop :=
  ∃ hG : Simple (graph G), RobustGap (graph G) hG η

def TypicalRobust : Prop :=
  ∀ (η δ : ℝ), 0<η → 0<δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (gCount n (fun G => noInducedSix G ∧ ¬ RobustEvent η G) : ℝ) ≤
      δ * gCount n noInducedSix

lemma mass_ratio_total {n : ℕ} : 1 ≤ gCount n noInducedSix := by
  classical
  have hn : (finiteGraphs (Fin n) noInducedSix).Nonempty := by
    refine ⟨fun _ _ => false,mem_filter.mpr ⟨mem_univ _,⟨⟨by simp [graph],by simp [graph]⟩,?_⟩⟩⟩
    rintro ⟨f,hf,hcy⟩
    have h := (hcy 0 1).2 (by decide)
    simp [graph] at h
  exact card_pos.mpr hn

#print axioms mass_ratio_total

theorem balanced_assembly_good {a b n : ℕ} (e : (Fin a ⊕ Fin b) ≃ Fin n)
    (t : SplitData a b) (hT : shortGirth t.1) (hA : ¬ HighIndependence t.1)
    {eta : ℝ} (hn : 2 ≤ eta * n) (hbal : |(b:ℝ)-(n:ℝ)/2| ≤ eta * n) :
    RobustEvent eta (Readjusted e t) := by
  classical
  let G := graph (Readjusted e t)
  let h : Graph (Fin n) := fun x y =>
    match e.symm x,e.symm y with | .inr i,.inr j => graph t.1 i j | _,_ => False
  let X : Finset (Fin n) := (univ : Finset (Fin a)).map ⟨fun i => e (Sum.inl i), fun _ _ he => Sum.inl.inj (e.injective he)⟩
  let Y : Finset (Fin n) := (univ : Finset (Fin b)).map ⟨fun i => e (Sum.inr i),fun _ _ he => Sum.inr.inj (e.injective he)⟩
  have all : ∀ x, x ∈ X ∨ x ∈ Y := by
    intro x
    cases ex : e.symm x with
    | inl i => exact Or.inl (mem_map.mpr ⟨i,mem_univ _,e.symm.injective (by change e.symm (e _) = _; rw [e.symm_apply_apply,ex])⟩)
    | inr j => exact Or.inr (mem_map.mpr ⟨j,mem_univ _,e.symm.injective (by change e.symm (e _) = _; rw [e.symm_apply_apply,ex])⟩)
  have hX : ∀ x ∈ X, ∃ i : Fin a, e.symm x=.inl i := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact ⟨i,e.symm_apply_apply _⟩
  have hY : ∀ x ∈ Y, ∃ i : Fin b, e.symm x=.inr i := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact ⟨i,e.symm_apply_apply _⟩
  have hh : Simple h := by
    refine ⟨?_,?_⟩
    · intro x y hxy
      cases ex : e.symm x <;> cases ey : e.symm y <;> simp [h,ex,ey] at hxy ⊢
      exact hT.1.symm hxy
    · intro x
      cases ex : e.symm x with
      | inl i => simp [h,ex]
      | inr j => simpa [h,ex] using hT.1.irr j
  have hc : CertOn G h X Y := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx y hy
      obtain ⟨i,hi⟩ := hX x hx; obtain ⟨j,hj⟩ := hX y hy
      simp [G,graph,Readjusted,assemble,hi,hj]
    · intro x hx y hy hxy
      obtain ⟨i,hi⟩ := hY x hx; obtain ⟨j,hj⟩ := hY y hy
      have hn : i≠j := fun hd => hxy (e.symm.injective (hi.trans ((congrArg Sum.inr hd).trans hj.symm)))
      cases ht : t.1 i j <;> simp [G,graph,h,Readjusted,assemble,hi,hj,hn,ht]
    · intro x y z
      cases ex : e.symm x <;> cases ey : e.symm y <;> cases ez : e.symm z <;>
        simp [h,ex,ey,ez]
      intro ha hb hc
      exact hT.2.1 _ _ _ ⟨ha,hb,hc⟩
    · intro x y z w hh₁ hh₂
      cases ex : e.symm x <;> cases ey : e.symm y <;> cases ez : e.symm z <;>
        cases ew : e.symm w <;> simp [h,ex,ey,ez,ew]
      intro hab had hcb hcd
      exact hT.2.2 _ _ _ _ (fun he => hh₁ (e.symm.injective (ex.trans ((congrArg Sum.inr he).trans ez.symm))))
        (fun he => hh₂ (e.symm.injective (ey.trans ((congrArg Sum.inr he).trans ew.symm)))) ⟨hab,had,hcb,hcd⟩
  have hyb : Y.card = b := by simp [Y]
  have har : AlphaBound h Y (7*(Y.card : ℝ)/20) := by
    intro A hsub hs
    let f : Fin b → Fin n := fun i => e (Sum.inr i)
    let A' : Finset (Fin b) := univ.filter (fun i => f i ∈ A)
    have hAA : A'.image f = A := by
      ext x
      constructor
      · rintro hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hi).2
      · intro hx
        obtain ⟨i,hi⟩ := hY x (hsub hx)
        have heq : f i = x := e.symm.injective (by simp [f,hi])
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,heq.symm ▸ hx⟩,heq⟩
    have hi : Function.Injective f := fun _ _ hf => Sum.inr.inj (e.injective hf)
    have hcd : A'.card = A.card := by rw [← hAA,card_image_of_injective _ hi]
    have hstable : Stable (graph t.1) A' := by
      intro i hi j hj hg
      have hs' := hs (f i) (mem_filter.mp hi).2 (f j) (mem_filter.mp hj).2
      apply hs'
      simpa [h,f] using hg
    rw [hyb,← hcd]
    exact high_independent_witness hA A' (subset_univ _) hstable
  have hG' := (assembly_certificate t hT).1
  have hG : Simple G := ⟨hG'.symm,fun x => hG'.irr (e.symm x)⟩
  exact ⟨hG,balanced_certificate_gap hG hh all hc har hn (by simpa [hyb] using hbal)⟩

#print axioms balanced_assembly_good


noncomputable def rankedBad (n : ℕ) (η : ℝ) : Finset (Code (Fin n)) :=
  (range (n+1)).biUnion fun b =>
    splitFamily (n-b) b n (fun H => shortGirth H ∧
      (η*n < |(b:ℝ)-(n:ℝ)/2| ∨ HighIndependence H))

def HasSplit {n : ℕ} (G : Code (Fin n)) : Prop :=
  ∃ b : ℕ, b ≤ n ∧ ∃ e : (Fin (n-b) ⊕ Fin b) ≃ Fin n,
    ∃ t : SplitData (n-b) b, shortGirth t.1 ∧ G = Readjusted e t

noncomputable def noSplit (n : ℕ) : Finset (Code (Fin n)) :=
  finiteGraphs (Fin n) fun G => noInducedSix G ∧ ¬ HasSplit G

theorem bad_decomposition {n : ℕ} {η : ℝ} (hηn : 2 ≤ η*n) :
    gCount n (fun G => noInducedSix G ∧ ¬ RobustEvent η G) ≤
      (noSplit n).card + (rankedBad n η).card := by
  classical
  apply le_trans (card_le_card (t := noSplit n ∪ rankedBad n η) ?_) (Finset.card_union_le _ _)
  intro G hG
  have hGB : noInducedSix G ∧ ¬ RobustEvent η G := by simpa only [finiteGraphs, mem_filter, mem_univ, true_and] using hG
  obtain ⟨hg,hbad⟩ := hGB
  apply mem_union.mpr
  by_cases hsplit : HasSplit G
  · right
    obtain ⟨b,hb,e,t,ht,rfl⟩ := hsplit
    apply mem_biUnion.mpr
    refine ⟨b,mem_range.mpr (by omega),?_⟩
    apply mem_image.mpr
    refine ⟨(e,t),mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨?_,mem_univ _⟩⟩,rfl⟩
    simp only [finiteGraphs, mem_filter, mem_univ, true_and]
    refine ⟨ht,?_⟩
    by_contra! h
    exact hbad (balanced_assembly_good e t ht h.2 hηn h.1)
  · left
    simpa only [noSplit, finiteGraphs, mem_filter, mem_univ, true_and] using And.intro hg hsplit


def exceptionalH (n b : ℕ) (η : ℝ) (H : Code (Fin b)) : Prop :=
  shortGirth H ∧ (η*n < |(b:ℝ)-(n:ℝ)/2| ∨ HighIndependence H)

theorem ranked_bad_bound (n : ℕ) (η : ℝ) {B : ℝ}
    (hB : ∀ b ≤ n, ((n^n : ℕ) : ℝ) *
      gCount b (exceptionalH n b η) * ((2:ℕ)^((n-b)*b) : ℕ) ≤ B) :
    ((rankedBad n η).card : ℝ) ≤ (n+1)*B := by
  classical
  have hh := Finset.card_biUnion_le (s := range (n+1)) (t := fun b =>
    splitFamily (n-b) b n (exceptionalH n b η))
  change (rankedBad n η).card ≤ _ at hh
  calc
    _ ≤ ↑(∑ b ∈ range (n+1), (splitFamily (n-b) b n (exceptionalH n b η)).card) := by exact_mod_cast hh
    _ ≤ ∑ _b ∈ range (n+1), B := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro b hb
      have hbn : b ≤ n := Nat.le_of_lt_succ (mem_range.mp hb)
      specialize hB b hbn
      have hc := split_family_card (Nat.sub_add_cancel hbn) (exceptionalH n b η)
      have hr : ((splitFamily (n-b) b n (exceptionalH n b η)).card : ℝ) ≤
          ((n^n : ℕ) : ℝ) * (gCount b (exceptionalH n b η) *
            ((2:ℕ)^((n-b)*b) : ℕ)) := by exact_mod_cast hc
      exact hr.trans (by simpa [mul_assoc] using hB)
    _ = _ := by simp [nsmul_eq_mul]


open Filter Real Asymptotics
open scoped Topology

noncomputable def bits (x : ℝ) : ℝ := Real.exp (Real.log 2*x)
noncomputable def sc (n : ℕ) : ℝ := (n:ℝ)*√(n:ℝ)

lemma bits_pos (x : ℝ) : 0 < bits x := Real.exp_pos _
lemma bits_mono : Monotone bits :=
  fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (Real.log_nonneg (by norm_num)))
lemma bits_add (x y : ℝ) : bits (x+y)=bits x*bits y := by
  simp [bits,mul_add,Real.exp_add]
lemma bits_nat (k : ℕ) : bits k = ((2:ℕ)^k : ℕ) := by
  rw [bits,mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  push_cast
  rfl
lemma sc_nonneg (n : ℕ) : 0 ≤ sc n := by unfold sc; positivity
lemma sc_mono : Monotone sc := by
  intro a b hab
  unfold sc
  have hr : (a:ℝ) ≤ b := by exact_mod_cast hab
  exact mul_le_mul hr (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _) (by positivity)

lemma sc_le_linear {n b : ℕ} {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hss : t ≤ s^2)
    (h : (b:ℝ) ≤ t*n) : sc b ≤ t*s*sc n := by
  unfold sc
  have hs' : √t ≤ s := by
    calc
      √t ≤ √(s^2) := Real.sqrt_le_sqrt hss
      _ = s := by rw [Real.sqrt_sq hs]
  have hB : √(b:ℝ) ≤ s*√(n:ℝ) := by
    calc
      _ ≤ √(t*(n:ℝ)) := Real.sqrt_le_sqrt h
      _ = _ := Real.sqrt_mul ht _
      _ ≤ _ := mul_le_mul_of_nonneg_right hs' (Real.sqrt_nonneg _)
  have h' := mul_le_mul h hB (Real.sqrt_nonneg _) (show 0 ≤ t*(n:ℝ) by positivity)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h'

lemma sc_ge_linear {n b : ℕ} {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hss : s^2 ≤ t)
    (h : t*n ≤ (b:ℝ)) : t*s*sc n ≤ sc b := by
  unfold sc
  have hs' : s ≤ √t := by
    calc
      s = √(s^2) := (Real.sqrt_sq hs).symm
      _ ≤ √t := Real.sqrt_le_sqrt hss
  have hB : s*√(n:ℝ) ≤ √(b:ℝ) := by
    calc
      _ ≤ √t*√(n:ℝ) := mul_le_mul_of_nonneg_right hs' (Real.sqrt_nonneg _)
      _ = _ := (Real.sqrt_mul ht _).symm
      _ ≤ _ := Real.sqrt_le_sqrt h
  have h' := mul_le_mul h hB (show 0 ≤ s*√(n:ℝ) by positivity) (show 0 ≤ (b:ℝ) by positivity)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h'

lemma cross_exponent {n b : ℕ} (hbn : b ≤ n) :
    (((n-b)*b : ℕ) : ℝ) = (n:ℝ)^2/4 - ((b:ℝ)-(n:ℝ)/2)^2 := by
  push_cast [Nat.cast_sub hbn]
  ring

lemma floor_half {n : ℕ} : |((n/2:ℕ) : ℝ)-(n:ℝ)/2| ≤ 1 := by
  have h₁ : 2*(n/2) ≤ n := by omega
  have h₂ : n ≤ 2*(n/2)+1 := by omega
  have e₁ : 2*((n/2:ℕ) : ℝ) ≤ (n:ℝ) := by exact_mod_cast h₁
  have e₂ : (n:ℝ) ≤ 2*((n/2:ℕ) : ℝ)+1 := by exact_mod_cast h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma sc_tendsto : Tendsto sc atTop atTop := by
  refine tendsto_atTop_mono' _ (f₁ := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_one] at hs
  simpa [sc] using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)

lemma relabel_eventually (c : ℝ) (hc : 0<c) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)*((n:ℝ)^n) ≤ bits (c*sc n) := by
  have hl : ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ) ≤
      (Real.log 2*c/3)*√(n:ℝ) := by
    have h := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hc' : 0 < Real.log 2*c/3 := by have := Real.log_pos (show (1:ℝ)<2 by norm_num); positivity
    filter_upwards [h.bound hc',eventually_ge_atTop (1:ℕ)] with n hn hn'
    have he : (1:ℝ) ≤ n := by exact_mod_cast hn'
    have hS : ((n:ℝ) ^ (1/2:ℝ)) = √(n:ℝ) := (Real.sqrt_eq_rpow _).symm
    simpa only [Function.comp_def,Real.norm_eq_abs,hS, abs_of_nonneg (Real.log_nonneg he),
      abs_of_nonneg (Real.sqrt_nonneg (n:ℝ))] using hn
  filter_upwards [hl,eventually_ge_atTop (2:ℕ)] with n hn htwo
  have herr : (2:ℝ) ≤ n := by exact_mod_cast htwo
  have hp : (0:ℝ)<n := by linarith
  have hpn : (0:ℝ)<n+1 := by positivity
  have hup : (n:ℝ)+1 ≤ (n:ℝ)^2 := by nlinarith
  have hlog : Real.log ((n:ℝ)+1) ≤ 2*Real.log (n:ℝ) := by
    calc
      _ ≤ Real.log ((n:ℝ)^2) := Real.strictMonoOn_log.monotoneOn (show (n:ℝ)+1 ∈ Set.Ioi 0 from hpn) (show (n:ℝ)^2 ∈ Set.Ioi 0 from pow_pos hp _) hup
      _ = _ := by rw [Real.log_pow]; norm_num
  have hnlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by linarith)
  have he : Real.log (((n:ℝ)+1)*((n:ℝ)^n)) ≤ Real.log 2*(c*sc n) := by
    rw [Real.log_mul (ne_of_gt hpn) (ne_of_gt (pow_pos hp _)), Real.log_pow]
    have hh : (3*(n:ℝ))*Real.log (n:ℝ) ≤ (3*(n:ℝ))*((Real.log 2*c/3)*√(n:ℝ)) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    have hlm : 2*Real.log (n:ℝ)+(n:ℝ)*Real.log (n:ℝ) ≤ 3*(n:ℝ)*Real.log (n:ℝ) := by
      nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) hnlog]
    unfold sc
    nlinarith
  calc
    _ = Real.exp (Real.log (((n:ℝ)+1)*((n:ℝ)^n))) :=
      (Real.exp_log (mul_pos hpn (pow_pos hp _))).symm
    _ ≤ _ := Real.exp_le_exp.mpr he


noncomputable def innerRate : ℝ := 16489/100000
noncomputable def outerRate : ℝ := 16495/100000

def ReedSplitInput : Prop := ∀ δ : ℝ, 0<δ →
  ∀ᶠ n : ℕ in atTop, ((noSplit n).card : ℝ) ≤ δ * gCount n noInducedSix

def LowerGirth : Prop := ∀ᶠ m : ℕ in atTop,
    bits ((7/15:ℝ)*sc m) ≤ gCount m shortGirth

def UpperGirth : Prop := ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ,
    (gCount m shortGirth : ℝ) ≤ bits (K*sc m)

def UpperHigh : Prop := ∀ᶠ m : ℕ in atTop,
    (gCount m (fun H => shortGirth H ∧ HighIndependence H) : ℝ) ≤
       bits ((4663/10000:ℝ)*sc m)

lemma split_lower_eventually (H : LowerGirth) : ∀ᶠ n : ℕ in atTop,
    bits ((n:ℝ)^2/4+outerRate*sc n) ≤ gCount n noInducedSix := by
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp H
  filter_upwards [eventually_ge_atTop (max (m₀*2) 100000)] with n hn
  let b := n/2
  have hbn : b ≤ n := by dsimp [b]; omega
  have hnmin : 100000 ≤ n := le_trans (le_max_right _ _) hn
  have hbm : m₀ ≤ b := by have h := le_trans (le_max_left _ _) hn; dsimp [b]; omega
  have hl := hm₀ b hbm
  have hc := lower_total_split (a := n-b) (b := b)
  rw [Nat.sub_add_cancel hbn] at hc
  have hcr : (gCount b shortGirth : ℝ)*((2:ℕ)^((n-b)*b) : ℕ) ≤
      gCount n noInducedSix := by exact_mod_cast hc
  rw [←bits_nat] at hcr
  have hnorm : (100000:ℝ) ≤ n := by exact_mod_cast hnmin
  have hf : |(b:ℝ)-(n:ℝ)/2| ≤ 1 := floor_half
  have hb : (49999/100000:ℝ)*n ≤ (b:ℝ) := by linarith [(abs_le.mp hf).1]
  have hsc := sc_ge_linear (n:=n) (b:=b) (t:=49999/100000) (s:=707/1000)
    (by norm_num) (by norm_num) (by norm_num) hb
  have hscn : (n:ℝ) ≤ sc n := by
    have hs := Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by linarith)
    rw [Real.sqrt_one] at hs
    simpa [sc] using (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n))
  have hsq : ((b:ℝ)-(n:ℝ)/2)^2 ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hf
    nlinarith [mul_nonneg (show 0 ≤ 1-((b:ℝ)-(n:ℝ)/2) by linarith)
      (show 0 ≤ 1+((b:ℝ)-(n:ℝ)/2) by linarith)]
  apply le_trans _ hcr
  apply le_trans _ (mul_le_mul_of_nonneg_right hl (le_of_lt (bits_pos _)))
  rw [←bits_add]
  apply bits_mono
  rw [cross_exponent hbn]
  unfold outerRate
  linarith

lemma gCount_mono {n : ℕ} {P Q : Code (Fin n) → Prop}
    (h : ∀ G, P G → Q G) : gCount n P ≤ gCount n Q := by
  classical
  apply card_le_card
  intro G hG
  simp only [finiteGraphs,mem_filter,mem_univ,true_and] at hG ⊢
  exact h G hG

lemma cut_upper_eventually (H₁ : UpperGirth) (H₂ : UpperHigh) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1/100000) :
    ∀ᶠ n : ℕ in atTop, ∀ b ≤ n,
      (gCount b (exceptionalH n b η) : ℝ)*((2:ℕ)^((n-b)*b) : ℕ) ≤
        bits ((n:ℝ)^2/4+innerRate*sc n) := by
  obtain ⟨K,hKn,hK⟩ := H₁
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp H₂
  have hlarge : ∀ᶠ n : ℕ in atTop, K/η^2 ≤ √(n:ℝ) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [hlarge,eventually_ge_atTop (3*m₀)] with n hs hn b hbn
  rw [←bits_nat]
  by_cases hw : η*n < |(b:ℝ)-(n:ℝ)/2|
  · have hcap : (gCount b (exceptionalH n b η) : ℝ) ≤ bits (K*sc b) := by
      apply le_trans _ (hK b)
      exact_mod_cast gCount_mono (P := exceptionalH n b η) (Q := shortGirth) (fun _ h => h.1)
    apply le_trans (mul_le_mul_of_nonneg_right hcap (le_of_lt (bits_pos _)))
    rw [← bits_add]
    apply bits_mono
    rw [cross_exponent hbn]
    have hparam : 0 ≤ η*(n:ℝ) := by positivity
    have hsq := pow_le_pow_left₀ hparam (le_of_lt hw) (n := 2)
    rw [sq_abs] at hsq
    have hs0 : 0 ≤ √(n:ℝ) := Real.sqrt_nonneg _
    have hs2 := Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
    have hsη : K ≤ √(n:ℝ)*η^2 := (div_le_iff₀ (by positivity)).mp hs
    have hbound : K*sc b ≤ η^2*(n:ℝ)^2 := calc
      _ ≤ K*sc n := mul_le_mul_of_nonneg_left (sc_mono hbn) hKn
      _ ≤ (√(n:ℝ)*η^2)*sc n := mul_le_mul_of_nonneg_right hsη (sc_nonneg _)
      _ = _ := by unfold sc; calc
        _ = η^2*(n:ℝ)*(√(n:ℝ))^2 := by ring
        _ = _ := by rw [hs2]; ring
    have hh : 0 ≤ innerRate*sc n := mul_nonneg (by unfold innerRate; norm_num) (sc_nonneg _)
    nlinarith
  · have hww := abs_le.mp (le_of_not_gt hw)
    have hsmall : (n:ℝ)/3 ≤ (b:ℝ) := by
      have hh : η*(n:ℝ) ≤ (1/100000:ℝ)*n := mul_le_mul_of_nonneg_right hη' (Nat.cast_nonneg _)
      linarith [hww.1]
    have hmb : m₀ ≤ b := by
      have hr : (3:ℝ)*m₀ ≤ (n:ℝ) := by exact_mod_cast hn
      exact_mod_cast (show (m₀:ℝ) ≤ b by linarith)
    have hcap : (gCount b (exceptionalH n b η) : ℝ) ≤ bits ((4663/10000:ℝ)*sc b) := by
      apply le_trans _ (hm₀ b hmb)
      exact_mod_cast gCount_mono (P := exceptionalH n b η) (Q := fun H => shortGirth H ∧ HighIndependence H) (fun _ h => ⟨h.1,h.2.resolve_left hw⟩)
    apply le_trans (mul_le_mul_of_nonneg_right hcap (le_of_lt (bits_pos _)))
    rw [← bits_add]
    apply bits_mono
    rw [cross_exponent hbn]
    have hb : (b:ℝ) ≤ (50001/100000:ℝ)*n := by
      have hh : η*(n:ℝ) ≤ (1/100000:ℝ)*n := mul_le_mul_of_nonneg_right hη' (Nat.cast_nonneg _)
      linarith [hww.2]
    have hsc := sc_le_linear (n:=n) (b:=b) (t:=50001/100000) (s:=442/625)
      (by norm_num) (by norm_num) (by norm_num) hb
    have hz := sc_nonneg n
    unfold innerRate
    linarith [sq_nonneg ((b:ℝ)-(n:ℝ)/2)]


lemma robustness_mono {n : ℕ} {G : Code (Fin n)} {η θ : ℝ}
    (hθη : θ ≤ η) (hG : RobustEvent θ G) : RobustEvent η G := by
  obtain ⟨hs,h₁,h₂,h₃⟩ := hG
  refine ⟨hs,?_,?_,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)) h₁
  · exact le_trans h₂ (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  · intro Z hZ
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)) (h₃ Z hZ)

lemma exp_gap_small {d δ : ℝ} (hd : 0<d) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, bits (-d*sc n) ≤ δ := by
  have hk : Real.log 2*d > 0 := by have := Real.log_pos (show (1:ℝ)<2 by norm_num); positivity
  have h : Tendsto (fun n => bits (-d*sc n)) atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => -(Real.log 2*d)*x) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hk)).mpr tendsto_id
    have hF := Real.tendsto_exp_atBot.comp (hh.comp sc_tendsto)
    convert hF using 1
    funext n
    dsimp [bits]
    congr 1
    ring
  exact (h.eventually_lt_const hδ).mono (fun _ h' => le_of_lt h')

lemma cut_fraction_eventually (HL : LowerGirth) (HU : UpperGirth) (HH : UpperHigh)
    {η δ : ℝ} (hη : 0<η) (hη' : η ≤ 1/100000) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ((rankedBad n η).card : ℝ) ≤ δ * gCount n noInducedSix := by
  filter_upwards [split_lower_eventually HL,cut_upper_eventually HU HH hη hη',
    relabel_eventually (2/100000) (by norm_num), exp_gap_small (d := 4/100000) (by norm_num) hδ] with n hl hu hre he
  let B := bits ((n:ℝ)^2/4+innerRate*sc n)
  have hcard := ranked_bad_bound n η (B := (n:ℝ)^n*B) (fun b hb => by
    rw [Nat.cast_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu b hb) (by positivity))
  calc
    _ ≤ ((n:ℝ)+1)*((n:ℝ)^n*B) := hcard
    _ = (((n:ℝ)+1)*(n:ℝ)^n)*B := by ring
    _ ≤ bits ((2/100000:ℝ)*sc n)*B := mul_le_mul_of_nonneg_right hre (le_of_lt (bits_pos _))
    _ = bits (-(4/100000:ℝ)*sc n) * bits ((n:ℝ)^2/4+outerRate*sc n) := by
      dsimp [B]
      rw [←bits_add,←bits_add]
      congr 1
      unfold outerRate innerRate
      ring
    _ ≤ δ * gCount n noInducedSix :=
      mul_le_mul he hl (le_of_lt (bits_pos _)) (le_of_lt hδ)

theorem typical_from_counts (HR : ReedSplitInput) (HL : LowerGirth) (HU : UpperGirth)
    (HH : UpperHigh) : TypicalRobust := by
  intro η δ hη hδ
  let θ := min η (1/100000)
  have hθ : 0 < θ := lt_min hη (by norm_num)
  have hθ' : θ ≤ 1/100000 := min_le_right _ _
  have hθη : θ ≤ η := min_le_left _ _
  have hδ' : 0 < δ/2 := by positivity
  have h2 : ∀ᶠ n : ℕ in atTop, 2 ≤ θ*(n:ℝ) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2/θ))
    exact h.mono fun _ hn => by linarith [(div_le_iff₀ hθ).mp hn]
  apply eventually_atTop.mp
  filter_upwards [HR (δ/2) hδ',cut_fraction_eventually HL HU HH hθ hθ' hδ',h2] with n hr hc hn
  have hbad := bad_decomposition hn
  have hbad' : (gCount n (fun G => noInducedSix G ∧ ¬ RobustEvent θ G) : ℝ) ≤
      (noSplit n).card + (rankedBad n θ).card := by exact_mod_cast hbad
  have hle : (gCount n (fun G => noInducedSix G ∧ ¬ RobustEvent η G) : ℝ) ≤
      gCount n (fun G => noInducedSix G ∧ ¬ RobustEvent θ G) := by
    exact_mod_cast gCount_mono (P := fun G => noInducedSix G ∧ ¬ RobustEvent η G) (Q := fun G => noInducedSix G ∧ ¬ RobustEvent θ G) (fun _ h => ⟨h.1,fun hs => h.2 (robustness_mono hθη hs)⟩)
  linarith

#print axioms typical_from_counts

def C4Free {m : ℕ} (H : Code (Fin m)) : Prop :=
    Simple (graph H) ∧ NoFourCycle (graph H)

def Prescribed {m : ℕ} (A : Finset (Fin m)) (H : Code (Fin m)) : Prop :=
    C4Free H ∧ Stable (graph H) A


noncomputable def partDegreeWeight {m : ℕ} {C D : Graph (Fin m)}
    (P : SmallParts C D) (u : Fin m) : ℝ :=
  let K := (P.kept u).image (P.cell u)
  ∑ S ∈ K, √(S.card : ℝ)

lemma partDegreeWeight_eq {m : ℕ} {C D : Graph (Fin m)}
    (P : SmallParts C D) (u : Fin m) :
    partDegreeWeight P u = ∑ x : Fin m, weight P u x := by
  classical
  unfold partDegreeWeight
  dsimp only
  let K := (P.kept u).image (P.cell u)
  have hh : (∑ x : Fin m, weight P u x) = ∑ x ∈ P.kept u, weight P u x := by
    symm
    apply sum_subset (subset_univ _)
    intro x _ hx
    simp [weight,hx]
  rw [hh,← sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem (P.cell u)) (weight P u)]
  change (∑ S ∈ K, _) = ∑ S ∈ K, _
  apply sum_congr rfl
  intro S hS
  obtain ⟨x,hx,hxS⟩ := mem_image.mp hS
  have hpart : ((P.kept u).filter (fun y => P.cell u y = S)) = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨hk,hh⟩ := mem_filter.mp hy
      rw [←hh]
      exact P.self_mem u y hk
    · intro hy
      rw [←hxS] at hy
      exact mem_filter.mpr ⟨P.part_inside u x hx hy,(P.coherent u x y hx hy).trans hxS⟩
  have hh' : ∀ y ∈ S, y ∈ (P.kept u).filter (fun z => P.cell u z = S) := by
    intro y hy
    rw [hpart]
    exact hy
  have hkS : ∀ y ∈ S, y ∈ P.kept u := fun y hy => (mem_filter.mp (hh' y hy)).1
  have hcel : ∀ y ∈ S, P.cell u y = S := fun y hy => (mem_filter.mp (hh' y hy)).2
  have hnon : S.Nonempty := ⟨x,hxS ▸ P.self_mem u x hx⟩
  have ht : 0 < √(S.card : ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast card_pos.mpr hnon)
  rw [hpart]
  symm
  calc
    _ = (S.card:ℝ)*(√(S.card:ℝ))⁻¹ := by
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_congr rfl (fun y hy => by rw [weight,if_pos (hkS y hy),hcel y hy])
    _ = _ := by
      have hs := Real.sq_sqrt (Nat.cast_nonneg S.card)
      rw [← div_eq_mul_inv,div_eq_iff (ne_of_gt ht)]
      nlinarith

/-- Raw unweighted container and encoding input only: the support-sensitive estimate
is intentionally not part of this input. -/
instance {V : Type} (D : Code V) (x y : V) : Decidable (graph D x y) := by
  unfold graph
  infer_instance

def YangRawEncoding : Prop := ∀ ε : ℝ, 0<ε →
  ∀ᶠ m : ℕ in atTop, ∀ A : Finset (Fin m),
    ∃ C D : Code (Fin m), ∃ P : SmallParts (graph C) (graph D),
      ∃ r Q : ℕ,
      Simple (graph C) ∧ Stable (graph C) A ∧
      (∀ x, (neigh (graph D) x).card ≤ r) ∧
      (∑ u : Fin m, ∑ v ∈ (univ.erase u).filter (fun v => ¬ graph D u v),
          (marked (graph C) (graph D) u v).card ≤ Q) ∧
      ((((r+1)*(∑ x : Fin m, (neigh (graph C) x).card)+Q : ℕ) : ℝ)) ≤ (ε*m)^2 ∧
      (gCount m (Prescribed A) : ℝ) ≤
        bits (ε*sc m + (∑ u : Fin m, partDegreeWeight P u)/2)

def PrescribedPressure : Prop := ∀ ε : ℝ, 0<ε →
  ∀ᶠ m : ℕ in atTop, ∀ A : Finset (Fin m),
    (gCount m (Prescribed A) : ℝ) ≤ bits ((pressureCoeff ((A.card:ℝ)/m)+ε)*sc m)

theorem pressure_from_encoding (Y : YangRawEncoding) : PrescribedPressure := by
  intro ε hε
  filter_upwards [Y (ε/2) (by positivity),eventually_ge_atTop (1:ℕ)] with m hY hm A
  obtain ⟨C,D,P,r,Q,hs,ha,hd,hq,hbudget,hcount⟩ := hY A
  simp_rw [partDegreeWeight_eq] at hcount
  let E : ℝ := (((r+1)*(∑ x : Fin m,(neigh (graph C) x).card)+Q : ℕ) : ℝ)
  have ht := prescribed_independent_finite hs P hd hq A ha
  change _ ≤ _ + _ + 2*√E*√(m:ℝ) at ht
  have hM : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have haC : (A.card : ℝ) ≤ m := by exact_mod_cast (card_le_univ A).trans_eq (Fintype.card_fin m)
  have hE : √E ≤ (ε/2)*m :=
    (Real.sqrt_le_sqrt hbudget).trans_eq (Real.sqrt_sq (by positivity))
  apply le_trans hcount
  apply bits_mono
  have hcs := normalized_prescribed_coeff hM haC
  have herr := mul_le_mul_of_nonneg_right hE (Real.sqrt_nonneg (m:ℝ))
  unfold sc
  linarith only [ht,hcs,herr]

theorem upperHigh_from_pressure (H : PrescribedPressure) : UpperHigh := by
  classical
  let den : ℝ := 100000
  have hp : 0 < (1/100000:ℝ) := by norm_num
  have hlarge : ∀ᶠ m : ℕ in atTop, (100000:ℝ) ≤ √(m:ℝ) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [H (1/100000) hp,eventually_ge_atTop (1:ℕ),hlarge] with m hp' hm hmlarge
  let sets := (univ : Finset (Finset (Fin m))).filter (fun A => 7*m ≤ 20*A.card)
  let all := sets.biUnion fun A => finiteGraphs (Fin m) (Prescribed A)
  let B := bits ((18649/40000 + 1/100000:ℝ)*sc m)
  have hsub : finiteGraphs (Fin m) (fun H => shortGirth H ∧ HighIndependence H) ⊆ all := by
    intro G hg
    simp only [finiteGraphs,mem_filter,mem_univ,true_and] at hg
    obtain ⟨hg,A,ha,hca⟩ := hg
    refine mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,hca⟩,?_⟩
    simp only [finiteGraphs,mem_filter,mem_univ,true_and]
    exact ⟨⟨hg.1,hg.2.2⟩,ha⟩
  have hM : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hEach (A) (hA : A ∈ sets) :
      ((finiteGraphs (Fin m) (Prescribed A)).card : ℝ) ≤ B := by
    apply le_trans (hp' A)
    apply bits_mono
    apply mul_le_mul_of_nonneg_right _ (sc_nonneg _)
    apply add_le_add_left
    apply pressure_is_small
    · apply (le_div_iff₀ hM).mpr
      have hh : (7:ℝ)*m ≤ 20*(A.card:ℝ) := by exact_mod_cast (mem_filter.mp hA).2
      linarith
    · apply (div_le_iff₀ hM).mpr
      have hh : (A.card : ℝ) ≤ m := by exact_mod_cast (card_le_univ A).trans_eq (Fintype.card_fin m)
      simpa using hh
  have hall := (card_le_card hsub).trans (card_biUnion_le (s := sets) (t := fun A => finiteGraphs (Fin m) (Prescribed A)))
  have hsCount : sets.card ≤ 2^m := by
    have h := card_le_univ sets
    simpa [Fintype.card_finset,Fintype.card_fin] using h
  have hd : (m:ℝ) ≤ (1/100000:ℝ)*sc m := by
    unfold sc
    nlinarith [mul_nonneg (show 0 ≤ √(m:ℝ)-100000 by linarith) (Nat.cast_nonneg m : 0≤(m:ℝ))]
  have hco : (gCount m (fun H => shortGirth H ∧ HighIndependence H) : ℝ) ≤
      ∑ A ∈ sets, ((finiteGraphs (Fin m) (Prescribed A)).card : ℝ) := by exact_mod_cast hall
  have hsc : (sets.card:ℝ) ≤ ((2:ℕ)^m : ℕ) := by exact_mod_cast hsCount
  calc
    _ ≤ _ := hco
    _ ≤ ∑ _A ∈ sets, B := sum_le_sum hEach
    _ = (sets.card:ℝ)*B := by simp [nsmul_eq_mul]
    _ ≤ (((2:ℕ)^m : ℕ) : ℝ)*B := mul_le_mul_of_nonneg_right hsc (le_of_lt (bits_pos _))
    _ = bits ((m:ℝ)+(18649/40000+1/100000:ℝ)*sc m) := by unfold B; rw [←bits_nat,←bits_add]
    _ ≤ _ := by apply bits_mono; linarith [sc_nonneg m]

#print axioms pressure_from_encoding
#print axioms upperHigh_from_pressure


theorem upperGirth_from_pressure (H : PrescribedPressure) : UpperGirth := by
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp (H (1/2) (by norm_num))
  let K : ℝ := max (m₀:ℝ) 1
  refine ⟨K,le_trans (by norm_num) (le_max_right _ _),?_⟩
  intro m
  by_cases hh : m₀ ≤ m
  · have hc : (gCount m shortGirth : ℝ) ≤ gCount m (Prescribed ∅) := by
      exact_mod_cast gCount_mono (P := shortGirth) (Q := Prescribed ∅) (fun _ h =>
        ⟨⟨h.1,h.2.2⟩,fun _ hx => (notMem_empty _ hx).elim⟩)
    apply hc.trans
    apply (hm₀ m hh ∅).trans
    apply bits_mono
    have hK : (1:ℝ) ≤ K := le_max_right _ _
    norm_num [pressureCoeff]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (sc_nonneg m)
  · have htot : (gCount m shortGirth) ≤ 2^(m*m) := by
      have hh := card_le_univ (finiteGraphs (Fin m) shortGirth)
      simpa [gCount,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul] using hh
    have htot' : (gCount m shortGirth : ℝ) ≤ ((2:ℕ)^(m*m) : ℕ) := by exact_mod_cast htot
    apply htot'.trans
    rw [←bits_nat]
    apply bits_mono
    have hM : (m:ℝ) ≤ K := by
      have h₁ : (m:ℝ) ≤ m₀ := by exact_mod_cast (le_of_lt (lt_of_not_ge hh))
      exact h₁.trans (le_max_left _ _)
    rw [Nat.cast_mul]
    have he : (m:ℝ) ≤ sc m := by
      by_cases h0 : m=0
      · simp [h0,sc]
      · have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1≤m by omega)
        have hs := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_one] at hs
        simpa [sc] using (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m))
    exact mul_le_mul hM he (Nat.cast_nonneg m) (le_trans (by norm_num) (le_max_right _ _))

#print axioms upperGirth_from_pressure

noncomputable def edgeSet {m : ℕ} (H : Code (Fin m)) : Finset (Fin m × Fin m) :=
  univ.filter fun p => p.1 < p.2 ∧ H p.1 p.2 = true

noncomputable def internalEdges {m : ℕ} (T : Finset (Fin m)) : Finset (Fin m × Fin m) :=
  univ.filter fun p => p.1 < p.2 ∧ p.1 ∈ T ∧ p.2 ∈ T

noncomputable def triangles {m : ℕ} (H : Code (Fin m)) : Finset (Finset (Fin m)) :=
  univ.filter fun T => T.card=3 ∧ internalEdges T ⊆ edgeSet H

lemma mem_internal {m : ℕ} {T : Finset (Fin m)} {p : Fin m × Fin m} :
    p ∈ internalEdges T ↔ p.1 < p.2 ∧ p.1 ∈ T ∧ p.2 ∈ T := by
  classical
  simp [internalEdges]

lemma mem_edgeSet {m : ℕ} {H : Code (Fin m)} {p : Fin m × Fin m} :
    p ∈ edgeSet H ↔ p.1 < p.2 ∧ graph H p.1 p.2 := by
  classical
  simp [edgeSet,graph]

lemma mem_triangles {m : ℕ} {H : Code (Fin m)} {T : Finset (Fin m)} :
    T ∈ triangles H ↔ T.card=3 ∧ internalEdges T ⊆ edgeSet H := by
  classical
  simp [triangles]

lemma internal_adj {m : ℕ} {H : Code (Fin m)} (hs : Simple (graph H))
    {T : Finset (Fin m)} (hT : T ∈ triangles H) {u v : Fin m}
    (hu : u ∈ T) (hv : v ∈ T) (hn : u ≠ v) : graph H u v := by
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · exact (mem_edgeSet.mp ((mem_triangles.mp hT).2 ((mem_internal (p := (u,v))).mpr ⟨hlt,hu,hv⟩))).2
  · exact hs.symm (mem_edgeSet.mp ((mem_triangles.mp hT).2 ((mem_internal (p := (v,u))).mpr ⟨hgt,hv,hu⟩))).2

lemma triangle_third {m : ℕ} {T : Finset (Fin m)} (hT : T.card=3)
    {u v : Fin m} (hu : u ∈ T) (hv : v ∈ T) (hn : u ≠ v) :
    ∃ w ∈ T, w ≠ u ∧ w ≠ v ∧ T = {u,v,w} := by
  classical
  have hsub : ({u,v} : Finset (Fin m)) ⊆ T := by simp [insert_subset,hu,hv]
  have hcard : ({u,v} : Finset (Fin m)).card < T.card := by simp [hT,hn]
  obtain ⟨w,hw,hwn⟩ := exists_mem_notMem_of_card_lt_card hcard
  simp only [mem_insert,mem_singleton,not_or] at hwn
  refine ⟨w,hw,hwn.1,hwn.2,?_⟩
  apply (eq_of_subset_of_card_le (by simp [insert_subset,hu,hv,hw]) _).symm
  simp [hT,hn,Ne.symm hwn.1,Ne.symm hwn.2]

lemma triangles_pairwise_disjoint {m : ℕ} {H : Code (Fin m)}
    (hs : Simple (graph H)) (hc : NoFourCycle (graph H)) :
    (triangles H : Set (Finset (Fin m))).PairwiseDisjoint internalEdges := by
  classical
  intro T hT S hS hTS
  change Disjoint (internalEdges T) (internalEdges S)
  rw [Finset.disjoint_left]
  rintro ⟨u,v⟩ h₁ h₂
  obtain ⟨huv,hu,hv⟩ := mem_internal.mp h₁
  obtain ⟨_,hu',hv'⟩ := mem_internal.mp h₂
  obtain ⟨w,hw,hwu,hwv,hTe⟩ := triangle_third (mem_triangles.mp hT).1 hu hv (ne_of_lt huv)
  obtain ⟨z,hz,hzu,hzv,hSe⟩ := triangle_third (mem_triangles.mp hS).1 hu' hv' (ne_of_lt huv)
  have hwz : w ≠ z := fun h => hTS (hTe.trans (h ▸ hSe.symm))
  exact hc u w v z (ne_of_lt huv) hwz ⟨internal_adj hs hT hu hw hwu.symm,
    internal_adj hs hS hu' hz hzu.symm,internal_adj hs hT hv hw hwv.symm,
    internal_adj hs hS hv' hz hzv.symm⟩

lemma internal_triangle_card {m : ℕ} {T : Finset (Fin m)} (hT : T.card=3) :
    (internalEdges T).card = 3 := by
  classical
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := Finset.card_eq_three.mp hT
  have aux (u v w : Fin m) (huv : u<v) (hvw : v<w) :
      internalEdges ({u,v,w} : Finset (Fin m)) = {(u,v),(u,w),(v,w)} := by
    ext ⟨p,q⟩
    have huw := lt_trans huv hvw
    simp only [mem_internal,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨hpq, rfl|rfl|rfl, rfl|rfl|rfl⟩
      all_goals first | exact (lt_irrefl _ hpq).elim | exact (not_lt_of_gt huv hpq).elim |
        exact (not_lt_of_gt hvw hpq).elim | exact (not_lt_of_gt huw hpq).elim | tauto
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> tauto
  have hc {u v w : Fin m} (huv : u<v) (hvw : v<w) :
      (internalEdges ({u,v,w} : Finset (Fin m))).card = 3 := by
    rw [aux u v w huv hvw]
    simp [ne_of_lt huv,ne_of_lt hvw]
  rcases lt_or_gt_of_ne hxy with hxy'|hxy' <;>
    rcases lt_or_gt_of_ne hxz with hxz'|hxz' <;> rcases lt_or_gt_of_ne hyz with hyz'|hyz'
  · rw [he]; exact hc hxy' hyz'
  · rw [show T = {x,z,y} by rw [he]; ext a; simp only [mem_insert,mem_singleton]; tauto]
    exact hc hxz' hyz'
  · exact (lt_asymm (lt_trans hxy' hyz') hxz').elim
  · rw [show T = {z,x,y} by rw [he]; ext a; simp only [mem_insert,mem_singleton]; tauto]
    exact hc hxz' hxy'
  · rw [show T = {y,x,z} by rw [he]; ext a; simp only [mem_insert,mem_singleton]; tauto]
    exact hc hxy' hxz'
  · exact (lt_asymm (lt_trans hyz' hxy') hxz').elim
  · rw [show T = {y,z,x} by rw [he]; ext a; simp only [mem_insert,mem_singleton]; tauto]
    exact hc hyz' hxz'
  · rw [show T = {z,y,x} by rw [he]; ext a; simp only [mem_insert,mem_singleton]; tauto]
    exact hc hyz' hxy'

noncomputable def leftover {m : ℕ} (H : Code (Fin m)) :=
  edgeSet H \ (triangles H).biUnion internalEdges

noncomputable def perTriangle {m : ℕ} (T : Finset (Fin m)) :=
  (internalEdges T).powerset.erase (internalEdges T)

abbrev BrownChoices {m : ℕ} (H : Code (Fin m)) :=
  ((T : ↥(triangles H)) → ↥(perTriangle T.val)) ×
  (↥(leftover H) → Bool)

lemma leftover_card {m : ℕ} {H : Code (Fin m)}
    (hs : Simple (graph H)) (hc : NoFourCycle (graph H)) :
    (leftover H).card + 3*(triangles H).card = (edgeSet H).card := by
  classical
  have hsub : (triangles H).biUnion internalEdges ⊆ edgeSet H := by
    intro e he
    obtain ⟨T,hT,heT⟩ := mem_biUnion.mp he
    exact (mem_triangles.mp hT).2 heT
  have hcard : ((triangles H).biUnion internalEdges).card = 3*(triangles H).card := by
    rw [Finset.card_biUnion (triangles_pairwise_disjoint hs hc)]
    calc
      _ = ∑ _T ∈ triangles H, 3 := sum_congr rfl fun T hT => internal_triangle_card (mem_triangles.mp hT).1
      _ = _ := by simp [mul_comm]
  rw [leftover,← hcard,Finset.card_sdiff_add_card_eq_card hsub]

lemma brown_choices_card {m : ℕ} (H : Code (Fin m)) :
    Fintype.card (BrownChoices H) =
      7^(triangles H).card * 2^(leftover H).card := by
  classical
  have hc (T : ↥(triangles H)) : (perTriangle T.val).card=7 := by
    rw [perTriangle,Finset.card_erase_of_mem (mem_powerset.mpr (Subset.rfl)),
      Finset.card_powerset,internal_triangle_card (mem_triangles.mp T.property).1]
    decide
  rw [Fintype.card_prod,Fintype.card_pi,Fintype.card_fun,Fintype.card_bool]
  simp [hc]

noncomputable def BrownEdges {m : ℕ} {H : Code (Fin m)} (t : BrownChoices H) :
    Finset (Fin m × Fin m) := by
  classical
  exact ((leftover H).attach.filter fun x => t.2 x).image Subtype.val ∪
    (univ : Finset ↥(triangles H)).biUnion fun T => (t.1 T).val

lemma brown_edge_sub {m : ℕ} {H : Code (Fin m)} (t : BrownChoices H) :
    BrownEdges t ⊆ edgeSet H := by
  classical
  intro e he
  rcases mem_union.mp he with hf|ht
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp hf
    exact (mem_sdiff.mp p.property).1
  · obtain ⟨T,_,hT⟩ := mem_biUnion.mp ht
    exact (mem_triangles.mp T.property).2 ((mem_powerset.mp (mem_erase.mp (t.1 T).property).2) hT)

lemma chosen_triangle_edge {m : ℕ} {H : Code (Fin m)} (hs : Simple (graph H))
    (hc : NoFourCycle (graph H)) {t : BrownChoices H} {e : Fin m × Fin m}
    (T : ↥(triangles H)) (he : e ∈ internalEdges T.val) :
    e ∈ BrownEdges t ↔ e ∈ (t.1 T).val := by
  classical
  constructor
  · intro hg
    rcases mem_union.mp hg with hf|ha
    · obtain ⟨p,_,rfl⟩ := mem_image.mp hf
      exact ((mem_sdiff.mp p.property).2 (mem_biUnion.mpr ⟨T.val,T.property,he⟩)).elim
    · obtain ⟨S,_,hS⟩ := mem_biUnion.mp ha
      have hsub := mem_powerset.mp (mem_erase.mp (t.1 S).property).2
      have heq : T = S := by
        apply Subtype.ext
        by_contra hd
        exact (Finset.disjoint_left.mp (triangles_pairwise_disjoint hs hc T.property S.property hd) he (hsub hS))
      subst S
      exact hS
  · intro hx
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨T,mem_univ _,hx⟩))

lemma chosen_free_edge {m : ℕ} {H : Code (Fin m)} (t : BrownChoices H)
    (e : ↥(leftover H)) :
    e.val ∈ BrownEdges t ↔ t.2 e = true := by
  classical
  constructor
  · intro hg
    rcases mem_union.mp hg with hf|ha
    · obtain ⟨p,hp,he⟩ := mem_image.mp hf
      have hh : p=e := Subtype.ext he
      subst p
      exact (mem_filter.mp hp).2
    · obtain ⟨S,_,hS⟩ := mem_biUnion.mp ha
      have hs := (mem_powerset.mp (mem_erase.mp (t.1 S).property).2) hS
      exact ((mem_sdiff.mp e.property).2 (mem_biUnion.mpr ⟨S.val,S.property,hs⟩)).elim
  · intro hf
    exact mem_union.mpr (Or.inl (mem_image.mpr ⟨e,mem_filter.mpr ⟨by simp,hf⟩,rfl⟩))

lemma brown_edges_inj {m : ℕ} {H : Code (Fin m)} (hs : Simple (graph H))
    (hc : NoFourCycle (graph H)) : Function.Injective (@BrownEdges m H) := by
  classical
  intro t u he
  apply Prod.ext
  · funext T
    apply Subtype.ext
    ext e
    by_cases ht : e ∈ internalEdges T.val
    · rw [← chosen_triangle_edge hs hc T ht,← chosen_triangle_edge hs hc T ht,he]
    · have ht₁ : e ∉ (t.1 T).val := fun h => ht ((mem_powerset.mp (mem_erase.mp (t.1 T).property).2) h)
      have ht₂ : e ∉ (u.1 T).val := fun h => ht ((mem_powerset.mp (mem_erase.mp (u.1 T).property).2) h)
      simp [ht₁,ht₂]
  · funext e
    have h := (chosen_free_edge t e).symm.trans (he ▸ chosen_free_edge u e)
    simpa using h


noncomputable def codeFromEdges {m : ℕ} (E : Finset (Fin m × Fin m)) :
    Code (Fin m) := fun u v => decide ((u,v) ∈ E ∨ (v,u) ∈ E)

lemma codeEdges_inverse {m : ℕ} {E : Finset (Fin m × Fin m)}
    (hE : ∀ p ∈ E, p.1 < p.2) : edgeSet (codeFromEdges E) = E := by
  classical
  ext ⟨u,v⟩
  rw [mem_edgeSet]
  change (u < v ∧ decide ((u,v) ∈ E ∨ (v,u) ∈ E) = true) ↔ _
  constructor
  · rintro ⟨hlt,hen⟩
    rcases of_decide_eq_true hen with h|h
    · exact h
    · exact (lt_asymm hlt (hE _ h)).elim
  · intro h
    exact ⟨hE _ h,decide_eq_true (Or.inl h)⟩

lemma codeEdges_subgraph {m : ℕ} {E : Finset (Fin m × Fin m)} {H : Code (Fin m)}
    (hs : Simple (graph H)) (hsub : E ⊆ edgeSet H) :
    ∀ {u v}, graph (codeFromEdges E) u v → graph H u v := by
  intro u v huv
  change decide ((u,v) ∈ E ∨ (v,u) ∈ E) = true at huv
  rcases of_decide_eq_true huv with h|h
  · exact (mem_edgeSet.mp (hsub h)).2
  · exact hs.symm (mem_edgeSet.mp (hsub h)).2

lemma brown_code_girth {m : ℕ} {H : Code (Fin m)} (hs : Simple (graph H))
    (hc : NoFourCycle (graph H)) (t : BrownChoices H) :
    shortGirth (codeFromEdges (BrownEdges t)) := by
  classical
  let E := BrownEdges t
  let G := codeFromEdges E
  have hsub : E ⊆ edgeSet H := brown_edge_sub t
  have hg (p : Fin m × Fin m) (hp : p ∈ E) : p.1<p.2 := (mem_edgeSet.mp (hsub hp)).1
  have hl {u v} (h : graph G u v) : graph H u v := codeEdges_subgraph hs hsub h
  have hEl : edgeSet G = E := codeEdges_inverse hg
  have hSymm : Simple (graph G) := by
    refine ⟨?_,fun u h => hs.irr u (hl h)⟩
    intro u v h
    change decide ((v,u) ∈ E ∨ (u,v) ∈ E) = true
    change decide ((u,v) ∈ E ∨ (v,u) ∈ E) = true at h
    exact decide_eq_true (of_decide_eq_true h).symm
  refine ⟨hSymm,?_,?_⟩
  · rintro u v w ⟨huv,huw,hvw⟩
    have hUV : u ≠ v := by intro h; subst v; exact hs.irr u (hl huv)
    have hUW : u ≠ w := by intro h; subst w; exact hs.irr u (hl huw)
    have hVW : v ≠ w := by intro h; subst w; exact hs.irr v (hl hvw)
    let T : Finset (Fin m) := {u,v,w}
    have hTcard : T.card=3 := by simp [T,hUV,hUW,hVW]
    have heG : internalEdges T ⊆ edgeSet G := by
      rintro ⟨x,y⟩ hedge
      obtain ⟨hxy,hx,hy⟩ := mem_internal.mp hedge
      apply mem_edgeSet.mpr
      refine ⟨hxy,?_⟩
      simp only [T,mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
      all_goals first | exact (lt_irrefl _ hxy).elim | assumption | exact hSymm.symm (by assumption)
    have hT : T ∈ triangles H := mem_triangles.mpr ⟨hTcard,fun _ h => hsub (hEl ▸ heG h)⟩
    let j : ↥(triangles H) := ⟨T,hT⟩
    have hinc : internalEdges T ⊆ (t.1 j).val := fun e he =>
      (chosen_triangle_edge hs hc j he).mp (show e ∈ E from by rw [←hEl]; exact heG he)
    have hproper := mem_erase.mp (t.1 j).property
    exact hproper.1 (le_antisymm (mem_powerset.mp hproper.2) hinc)
  · rintro a b c d hne₁ hne₂ ⟨h₁,h₂,h₃,h₄⟩
    exact hc a b c d hne₁ hne₂ ⟨hl h₁,hl h₂,hl h₃,hl h₄⟩

theorem brown_subgraphs_count {m : ℕ} {H : Code (Fin m)} (hs : Simple (graph H))
    (hc : NoFourCycle (graph H)) :
    7^(triangles H).card * 2^(leftover H).card ≤ gCount m shortGirth := by
  classical
  rw [← brown_choices_card H]
  let f : BrownChoices H → ↥(finiteGraphs (Fin m) shortGirth) := fun t =>
    ⟨codeFromEdges (BrownEdges t),by
      simp only [finiteGraphs, mem_filter, mem_univ,true_and]
      exact brown_code_girth hs hc t⟩
  have hi : Function.Injective f := by
    intro t u he
    apply brown_edges_inj hs hc
    have hh := congrArg (fun t : ↥(finiteGraphs (Fin m) shortGirth) => edgeSet t.val) he
    change edgeSet (codeFromEdges (BrownEdges t))=edgeSet (codeFromEdges (BrownEdges u)) at hh
    simpa only [codeEdges_inverse (fun _ h => (mem_edgeSet.mp (brown_edge_sub _ h)).1)] using hh
  simpa [gCount] using Fintype.card_le_of_injective f hi

#print axioms brown_subgraphs_count

lemma bits_mul_nat (s : ℝ) (k : ℕ) : bits ((k:ℝ)*s)=bits s^k := by
  unfold bits
  rw [show Real.log 2*((k:ℝ)*s) = (k:ℝ)*(Real.log 2*s) by ring,Real.exp_nat_mul]

noncomputable def brownCoeff : ℝ := Real.log 7 / (3*Real.log 2)

lemma brownCoeff_pos : 0 < brownCoeff := by
  unfold brownCoeff
  exact div_pos (Real.log_pos (by norm_num)) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

lemma brownCoeff_le : brownCoeff ≤ 1 := by
  have hlam : Real.log 7 ≤ Real.log ((2:ℝ)^3) :=
    Real.strictMonoOn_log.monotoneOn (show (7:ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (2:ℝ)^3 ∈ Set.Ioi 0 by norm_num) (by norm_num)
  rw [Real.log_pow] at hlam
  unfold brownCoeff
  apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<3) (Real.log_pos (by norm_num : (1:ℝ)<2)))).mpr
  simpa using hlam

lemma brownCoeff_large : (7/15:ℝ) < brownCoeff/2 := by
  have h : Real.log ((2:ℝ)^14) < Real.log ((7:ℝ)^5) :=
    Real.strictMonoOn_log (show (2:ℝ)^14 ∈ Set.Ioi 0 by norm_num)
      (show (7:ℝ)^5 ∈ Set.Ioi 0 by norm_num) (by norm_num)
  simp only [Real.log_pow,Nat.cast_ofNat] at h
  have hpos := Real.log_pos (show (1:ℝ)<2 by norm_num)
  apply (lt_div_iff₀ (show (0:ℝ)<2 by norm_num)).mpr
  unfold brownCoeff
  apply (lt_div_iff₀ (show 0 < 3*Real.log 2 by positivity)).mpr
  linarith

theorem girth_count_from_polarity_graph {m : ℕ} {H : Code (Fin m)}
    (hs : Simple (graph H)) (hc : NoFourCycle (graph H)) :
    bits (brownCoeff*(edgeSet H).card) ≤ gCount m shortGirth := by
  let j := (triangles H).card
  let k := (leftover H).card
  have hck : ((edgeSet H).card : ℝ) = (k:ℝ)+3*j := by
    exact_mod_cast (leftover_card hs hc).symm
  have h7 : bits (3*brownCoeff)=7 := by
    have hv : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (show (1:ℝ)<2 by norm_num))
    unfold bits brownCoeff
    rw [show Real.log 2*(3*(Real.log 7/(3*Real.log 2))) = Real.log 7 by field_simp]
    exact Real.exp_log (by norm_num)
  calc
    _ = bits ((j:ℝ)*(3*brownCoeff))*bits (brownCoeff*k) := by
      rw [←bits_add, hck]
      congr 1
      ring
    _ ≤ (7:ℝ)^j*bits k := by
      rw [bits_mul_nat,h7]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply bits_mono
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) brownCoeff_le
    _ ≤ _ := by
      rw [bits_nat]
      exact_mod_cast brown_subgraphs_count hs hc

def BrownPolarityInput : Prop := ∀ δ : ℝ, 0<δ → ∀ᶠ m : ℕ in atTop,
    ∃ H : Code (Fin m), Simple (graph H) ∧ NoFourCycle (graph H) ∧
      (1/2-δ)*sc m ≤ ((edgeSet H).card : ℝ)

def LowerGirthPressure : Prop := ∀ r : ℝ, r < brownCoeff/2 →
    ∀ᶠ m : ℕ in atTop, bits (r*sc m) ≤ gCount m shortGirth

theorem lower_pressure_from_polarity (H : BrownPolarityInput) : LowerGirthPressure := by
  intro r hr
  let δ := (brownCoeff/2-r)/brownCoeff
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr) brownCoeff_pos
  filter_upwards [H δ hδ] with m hm
  obtain ⟨P,hP,hC,hE⟩ := hm
  apply le_trans _ (girth_count_from_polarity_graph hP hC)
  apply bits_mono
  have he : brownCoeff*(1/2-δ)=r := by
    dsimp [δ]
    field_simp [ne_of_gt brownCoeff_pos]
    ring
  have hh := mul_le_mul_of_nonneg_left hE brownCoeff_pos.le
  rw [←mul_assoc,he] at hh
  exact hh

theorem lowerGirth_from_polarity (H : BrownPolarityInput) : LowerGirth :=
  lower_pressure_from_polarity H _ brownCoeff_large

#print axioms lowerGirth_from_polarity

/-- Absence of an induced four-cycle in the complement side. For a simple graph
the four edges force the adjacent vertices to be distinct, and we explicitly
ask that the two opposite vertex pairs are distinct and nonadjacent. -/
def NoInducedFour {V : Type} (G : Graph V) : Prop :=
  ∀ a b c d : V, a ≠ c → b ≠ d → ¬ G a c → ¬ G b d →
    ¬(G a b ∧ G a d ∧ G c b ∧ G c d)

def ReedSide {m : ℕ} (H : Code (Fin m)) : Prop :=
    Simple (graph H) ∧ NoTriangle (graph H) ∧ NoInducedFour (graph H)

lemma reedSide_shortGirth {m : ℕ} {H : Code (Fin m)} (h : ReedSide H) : shortGirth H := by
  refine ⟨h.1,h.2.1,?_⟩
  intro a b c d hne₁ hne₂ he
  obtain ⟨hab,had,hcb,hcd⟩ := he
  have hac : ¬graph H a c := fun he => h.2.1 a b c ⟨hab,he,h.1.symm hcb⟩
  have hbd : ¬graph H b d := fun he => h.2.1 a b d ⟨hab,had,he⟩
  exact h.2.2 a b c d hne₁ hne₂ hac hbd ⟨hab,had,hcb,hcd⟩

def HasReedPartition {n : ℕ} (G : Code (Fin n)) : Prop :=
  ∃ b : ℕ, b ≤ n ∧ ∃ e : (Fin (n-b) ⊕ Fin b) ≃ Fin n,
    ∃ t : SplitData (n-b) b, ReedSide t.1 ∧ G = Readjusted e t

def ReedTypicalPartition : Prop := ∀ δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop,
    (gCount n (fun G => noInducedSix G ∧ ¬HasReedPartition G) : ℝ) ≤
      δ*gCount n noInducedSix

lemma reedInput_from_partition (h : ReedTypicalPartition) : ReedSplitInput := by
  intro δ hδ
  filter_upwards [h δ hδ] with n hn
  apply le_trans _ hn
  have hh := gCount_mono (P := fun G : Code (Fin n) => noInducedSix G ∧ ¬HasSplit G)
      (Q := fun G => noInducedSix G ∧ ¬HasReedPartition G) (by
    intro G hG
    refine ⟨hG.1,?_⟩
    rintro ⟨b,hb,e,t,ht,he⟩
    exact hG.2 ⟨b,hb,e,t,reedSide_shortGirth ht,he⟩)
  exact_mod_cast hh

#print axioms reedInput_from_partition


def GirthIndependenceTail : Prop :=
  ∀ᶠ m : ℕ in atTop,
    (gCount m (fun H => shortGirth H ∧ HighIndependence H) : ℝ) ≤
      bits (-(11/30000:ℝ)*sc m) * gCount m shortGirth

theorem girth_independence_tail (HL : LowerGirth) (HU : UpperHigh) :
    GirthIndependenceTail := by
  filter_upwards [HL,HU] with m hl hu
  apply hu.trans
  calc
    _ = bits (-(11/30000:ℝ)*sc m)*bits ((7/15:ℝ)*sc m) := by
      rw [←bits_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (le_of_lt (bits_pos _))

theorem typical_induced_C6_chromatic_gap
    (reed_2025 : ReedTypicalPartition)
    (yang_morris_saxton_raw : YangRawEncoding)
    (brown_polarity_and_pnt : BrownPolarityInput) :
    PrescribedPressure ∧ LowerGirthPressure ∧ GirthIndependenceTail ∧ TypicalRobust := by
  have hP := pressure_from_encoding yang_morris_saxton_raw
  have hL := lowerGirth_from_polarity brown_polarity_and_pnt
  have hU := upperHigh_from_pressure hP
  exact ⟨hP,lower_pressure_from_polarity brown_polarity_and_pnt,
    girth_independence_tail hL hU,
    typical_from_counts (reedInput_from_partition reed_2025) hL (upperGirth_from_pressure hP) hU⟩

#print axioms girth_independence_tail
#print axioms typical_induced_C6_chromatic_gap

end
end Counting
end OSP.InducedC6
