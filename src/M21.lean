import M20

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

omit [Fintype I] in
theorem Aim.dual [Fintype α] (H:S.Aim i N) (hc:Fintype.card α=4)
    (a:α) (f:α→ℝ):∃d:R4,S.normal i d=0 ∧ ∀b,b≠a→extend (N b) d=f b:=by
  classical
  let G:={b:α//b≠a}
  have hg:Fintype.card G=3:=by
    rw [show Fintype.card G=Fintype.card {b:α//¬b=a} from rfl,
      Fintype.card_subtype_compl,Fintype.card_subtype_eq,hc]
  let U:=S.tower i (fun b:G=>N b)
  have f0(d:R4) (h:U d=0):d=0:=by
    have hi:S.normal i d=0:=congrArg Prod.fst h
    have he(b)(hb:b≠a):extend (N b) d=0:=congrFun (congrArg Prod.snd h) ⟨b,hb⟩
    rcases le_total 0 (extend (N a) d) with ha|ha
    · refine H.lock hi (fun b=>?_);by_cases hb:b=a
      · rwa [hb]
      exact (he b hb).ge
    apply neg_eq_zero.mp
    refine H.lock (by rw [map_neg,hi,neg_zero]) (fun b=>?_)
    rw [map_neg,neg_nonneg]
    by_cases hb:b=a
    · rwa [hb]
    exact (he b hb).le
  have hi:Function.Injective U:=fun x y e=>sub_eq_zero.mp
    (f0 (x-y) (by rw [map_sub,e,sub_self]))
  have hs:Function.Surjective U:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [R4,Module.finrank_prod,hg])).mp hi
  obtain ⟨d,hd⟩:=hs (0,fun b:G=>f b)
  exact ⟨d,congrArg Prod.fst hd,fun b hb=>congrFun (congrArg Prod.snd hd) ⟨b,hb⟩⟩

end Oda.Concrete.Smooth

