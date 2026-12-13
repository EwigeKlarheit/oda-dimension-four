import L27

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar.Pad
open OdaXII Oda.Assembly
variable {I J : Type*} (P : Pad) (A : I → Row) (B : J → Row)

theorem closedRegion : IsClosed {p | P.body A p} ∧ Convex ℝ {p | P.body A p} := by
  have eq: {p|P.body A p}={p|p-embed P.a ∈ P.axis} ∩ ⋂ i,{p|-(A i).c ≤ extend (A i).n p}:=by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Set.mem_inter_iff,body,on,Row.r,neg_le_iff_add_nonneg,add_comm]
  rw [eq]
  constructor
  · refine IsClosed.inter ?_ (isClosed_iInter fun i=>?_ )
    · exact P.axis.closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)
    exact isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional _)
  refine Convex.inter ?_ (convex_iInter fun i=>convex_halfSpace_ge (extend (A i).n).isLinear _)
  intro p hp q hq a b ha hb he
  change a • p + b • q - embed P.a ∈ P.axis
  rw [show a • p+b • q-embed P.a=a • (p-embed P.a)+b • (q-embed P.a) by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]]
  exact P.axis.add_mem (P.axis.smul_mem _ hp) (P.axis.smul_mem _ hq)

theorem overlap (hc:IsCompact {p|P.body B p})
    (ok:∀ f:R4 →ₗ[ℝ] ℝ, ∃x y,P.holds A x ∧ P.holds B y ∧ f (embed x) ≤ f (embed y)) :
    ∃p,P.body A p ∧ P.body B p :=by
  by_contra hn
  obtain ⟨f,u,v,hu,huv,hv⟩:=geometric_hahn_banach_compact_closed
    (P.closedRegion B).2 hc (P.closedRegion A).2 (P.closedRegion A).1
    (Set.disjoint_left.mpr fun {p} h k=>hn ⟨p,k,h⟩)
  obtain ⟨x,y,hx,hy,he⟩:=ok f.toLinearMap
  exact ((hu _ (P.real_of_int _ hy)).trans (huv.trans (hv _ (P.real_of_int _ hx)))).not_ge he

end Oda.Concrete.Planar.Pad

