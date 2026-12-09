import BorsukSevenThinRectSelect
import BorsukSevenThinCert2
namespace OSP.Borsuk.ThinCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem rect_link_2 (h : Fin 4) (t : Fin 5) :
    ∃ tree : QPProof QPLeaf, tree.check (leafOK (rectAt 2 h t).gate) (rectAt 2 h t).box=true := by
  fin_cases h <;> fin_cases t
  · exact ⟨Band2.t0,Band2.ok0⟩
  · exact ⟨Band2.t1,Band2.ok1⟩
  · exact ⟨Band2.t2,Band2.ok2⟩
  · exact ⟨Band2.t3,Band2.ok3⟩
  · exact ⟨Band2.t4,Band2.ok4⟩
  · exact ⟨Band2.t5,Band2.ok5⟩
  · exact ⟨Band2.t6,Band2.ok6⟩
  · exact ⟨Band2.t7,Band2.ok7⟩
  · exact ⟨Band2.t8,Band2.ok8⟩
  · exact ⟨Band2.t9,Band2.ok9⟩
  · exact ⟨Band2.t10,Band2.ok10⟩
  · exact ⟨Band2.t11,Band2.ok11⟩
  · exact ⟨Band2.t12,Band2.ok12⟩
  · exact ⟨Band2.t13,Band2.ok13⟩
  · exact ⟨Band2.t14,Band2.ok14⟩
  · exact ⟨Band2.t15,Band2.ok15⟩
  · exact ⟨Band2.t16,Band2.ok16⟩
  · exact ⟨Band2.t17,Band2.ok17⟩
  · exact ⟨Band2.t18,Band2.ok18⟩
  · exact ⟨Band2.t19,Band2.ok19⟩
#print axioms rect_link_2
end OSP.Borsuk.ThinCertificate
