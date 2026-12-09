import BorsukSevenThinRectSelect
import BorsukSevenThinBlocks4
namespace OSP.Borsuk.ThinCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem rect_link_4 (h : Fin 4) (t : Fin 5) :
    ∃ tree : QPProof QPLeaf, tree.check (leafOK (rectAt 4 h t).gate) (rectAt 4 h t).box=true := by
  fin_cases h <;> fin_cases t
  · exact ⟨Block4.t0,Block4.ok0⟩
  · exact ⟨Block4.t1,Block4.ok1⟩
  · exact ⟨Block4.t2,Block4.ok2⟩
  · exact ⟨Block4.t3,Block4.ok3⟩
  · exact ⟨Block4.t4,Block4.ok4⟩
  · exact ⟨Block4.t5,Block4.ok5⟩
  · exact ⟨Block4.t6,Block4.ok6⟩
  · exact ⟨Block4.t7,Block4.ok7⟩
  · exact ⟨Block4.t8,Block4.ok8⟩
  · exact ⟨Block4.t9,Block4.ok9⟩
  · exact ⟨Block4.t10,Block4.ok10⟩
  · exact ⟨Block4.t11,Block4.ok11⟩
  · exact ⟨Block4.t12,Block4.ok12⟩
  · exact ⟨Block4.t13,Block4.ok13⟩
  · exact ⟨Block4.t14,Block4.ok14⟩
  · exact ⟨Block4.t15,Block4.ok15⟩
  · exact ⟨Block4.t16,Block4.ok16⟩
  · exact ⟨Block4.t17,Block4.ok17⟩
  · exact ⟨Block4.t18,Block4.ok18⟩
  · exact ⟨Block4.t19,Block4.ok19⟩
#print axioms rect_link_4
end OSP.Borsuk.ThinCertificate
