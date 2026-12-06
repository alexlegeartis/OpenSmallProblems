/- OSP Nayar–Tkocz, equality for finite p: the basis exchange argument.
This file verifies the finite algebra, not the measure-theoretic argument. -/
namespace OSP.NayarTkocz
universe u v w

structure AddLaws (S : Type v) [Add S] where
  assoc : ∀ a b c : S, (a+b)+c = a+(b+c)
  comm : ∀ a b : S, a+b = b+a
  cancel : ∀ {a b c : S}, a+c = b+c → a = b

def score {I : Type u} {S : Type v} [Zero S] [Add S] (d : I → S) : List I → S
  | [] => 0
  | a::as => d a + score d as

def exchange {I : Type u} [DecidableEq I] (b i : I) (B : List I) : List I :=
  B.map (fun a => if a = b then i else a)

private theorem exchange_absent {I : Type u} [DecidableEq I] {b : I} (i : I)
    {B : List I} (hb : b ∉ B) : exchange b i B = B := by
  induction B with
  | nil => rfl
  | cons a as ih =>
    have hh : a ≠ b := fun he => hb (by simp [he])
    have ht : b ∉ as := fun h => hb (by simp [h])
    change (if a = b then i else a) :: exchange b i as = a :: as
    rw [if_neg hh, ih ht]

private theorem exchange_score {I : Type u} {S : Type v} [DecidableEq I] [Zero S] [Add S]
    (laws : AddLaws S) (d : I → S) {B : List I} {b : I} (i : I)
    (hn : B.Nodup) (hb : b ∈ B) :
    ∃ c : S, score d B = d b+c ∧ score d (exchange b i B) = d i+c := by
  induction B with
  | nil => simp at hb
  | cons a as ih =>
    have hh := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hb with he | ht
    · subst b
      have htail := exchange_absent i hh.1
      refine ⟨score d as, rfl, ?_⟩
      change score d ((if a = a then i else a) :: exchange a i as) = _
      simp [score, htail]
    · have hne : a ≠ b := fun he => hh.1 (he.symm ▸ ht)
      obtain ⟨c,hc,hc'⟩ := ih hh.2 ht
      refine ⟨d a+c, ?_, ?_⟩
      · change d a + score d as = _
        rw [hc, ← laws.assoc, laws.comm (d a) (d b), laws.assoc]
      · change score d ((if a = b then i else a) :: exchange b i as) = _
        simp only [if_neg hne, score, hc']
        rw [← laws.assoc, laws.comm (d a) (d i), laws.assoc]

structure MulAddLaws (R : Type w) [Zero R] [Add R] [Mul R] where
  mulZero : ∀ a : R, a*0 = 0
  zeroMul : ∀ a : R, 0*a = 0
  distribute : ∀ a b c : R, a*(b+c) = a*b+a*c
  assoc : ∀ a b c : R, (a*b)*c = a*(b*c)
  comm : ∀ a b : R, a*b = b*a

def chart {I : Type u} {R : Type w} [Zero R] [Add R] [Mul R]
    (a : I → R) (x : I → R) : List I → R
  | [] => 0
  | b::bs => a b*x b+chart a x bs

private theorem chart_dilation {I : Type u} {S : Type v} {R : Type w}
    [Zero R] [Add R] [Mul R] (laws : MulAddLaws R) (d : I→S) (scale : S→R)
    (a x : I→R) (B : List I) (i : I) (he : ∀ b ∈ B, a b ≠ 0 → d i = d b) :
    chart a (fun b => scale (d b)*x b) B = scale (d i)*chart a x B := by
  induction B with
  | nil => simp [chart,laws.mulZero]
  | cons b bs ih =>
    rw [chart, chart, laws.distribute, ih (fun j hj => he j (by simp [hj]))]
    congr 1
    by_cases h : a b = 0
    · rw [h, laws.zeroMul, laws.zeroMul, laws.mulZero]
    · rw [← he b (by simp) h, ← laws.assoc, laws.comm (a b) (scale (d i)), laws.assoc]

/-- Equal sums over bases force coordinate chart equivariance under every
chosen scale function, given the standard one-column basis-exchange criterion. -/
theorem equal_basis_scores_dilate_chart {I : Type u} {S : Type v} {R : Type w}
    [DecidableEq I] [Zero S] [Add S] [Zero R] [Add R] [Mul R]
    (la : AddLaws S) (lm : MulAddLaws R) (d : I→S) (A : I→I→R)
    (B : List I) (basis : List I → Prop) (hb : basis B) (hn : B.Nodup)
    (pivot : ∀ i b, b ∈ B → A i b ≠ 0 → basis (exchange b i B))
    (same : ∀ P Q, basis P → basis Q → score d P = score d Q)
    (scale : S→R) (x : I→R) (i : I) :
    chart (A i) (fun b => scale (d b)*x b) B = scale (d i)*chart (A i) x B := by
  apply chart_dilation lm _ _ _ _ _ _
  intro b hmem ha
  obtain ⟨c,h₁,h₂⟩ := exchange_score la d i hn hmem
  have hs := same (exchange b i B) B (pivot i b hmem ha) hb
  rw [h₁,h₂] at hs
  exact la.cancel hs

end OSP.NayarTkocz
#print axioms OSP.NayarTkocz.equal_basis_scores_dilate_chart

namespace OSP.NayarTkocz

def inSection {I : Type u} {R : Type w} [Zero R] [Add R] [Mul R]
    (A : I→I→R) (B : List I) (y : I→R) : Prop :=
  ∃ x : I→R, ∀ i, y i = chart (A i) x B

/-- Invertible diagonal scaling preserves the entire represented section,
not just individual coefficients or one inclusion. -/
theorem equal_basis_scores_preserve_section {I : Type u} {S : Type v} {R : Type w}
    [DecidableEq I] [Zero S] [Add S] [Zero R] [Add R] [Mul R] [OfNat R 1]
    (la : AddLaws S) (lm : MulAddLaws R) (d : I→S) (A : I→I→R)
    (B : List I) (basis : List I → Prop) (hb : basis B) (hn : B.Nodup)
    (pivot : ∀ i b, b ∈ B → A i b ≠ 0 → basis (exchange b i B))
    (same : ∀ P Q, basis P → basis Q → score d P = score d Q)
    (scale inv : S→R) (inverse : ∀ a, inv a * scale a = 1)
    (oneMul : ∀ a : R, 1*a = a) (y : I→R) :
    inSection A B (fun i => scale (d i)*y i) ↔ inSection A B y := by
  have push (s : S→R) (z : I→R) (hz : inSection A B z) :
      inSection A B (fun i => s (d i)*z i) := by
    obtain ⟨x,hx⟩ := hz
    refine ⟨fun b => s (d b)*x b, ?_⟩
    intro i
    exact (congrArg (fun t => s (d i)*t) (hx i)).trans
      (equal_basis_scores_dilate_chart la lm d A B basis hb hn pivot same s x i).symm
  constructor
  · intro h
    have he : (fun i => inv (d i)*(scale (d i)*y i)) = y := by
      funext i
      rw [← lm.assoc, inverse, oneMul]
    rw [← he]
    exact push inv _ h
  · exact push scale y

end OSP.NayarTkocz
#print axioms OSP.NayarTkocz.equal_basis_scores_preserve_section
