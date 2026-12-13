import M11

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

theorem Seal.formation [Fintype α] (A:S.Seal z i B N T) (R:S.Outside z i)
    (E:∀x:L4,S.sl i x=0→ (∀a,B a=false→N a x<T a)→ Site V 1 x):
    ∃(B':Fin 8→Bool),∃N' T' X',S.Eight z i B' N' T' X' :=by
  classical
  obtain ⟨G,hg,A'⟩:=A.core R
  let L:=Finset.univ.filter (fun a=>B a=false ∨ a∈G)
  have inc(a:α)(ha:B a=false ∨ a∈G):a∈L:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  have D:S.Bars i (fun a:L=>N a) (fun a:L=>T a):=by
    intro x hx
    obtain ⟨a,ha⟩:=A'.bars x hx
    exact ⟨⟨a,inc _ (.inr a.property)⟩,ha⟩
  have hc:Fintype.card {a:L// B a=true}≤4:=by
    let f:{a:L//B a=true}→{a:G//B a=true}:=fun a=>
      ⟨⟨a.val,((Finset.mem_filter.mp a.val.property).2).resolve_left
        (by rw [a.property];decide)⟩,a.property⟩
    have hi:Function.Injective f:=by
      intro a b h
      exact Subtype.ext (Subtype.ext (congrArg (fun a:{a:G//B a=true}=>a.val.val) h))
    have ht:=(A'.total R true).2
    rw [Fintype.card_coe,hg] at ht
    exact (Fintype.card_le_of_injective _ hi).trans (by omega)
  obtain ⟨W,U,hh⟩:=(A.select L D).expand_true R hc
    (fun x hx he=>E x hx (fun a ha=>he ⟨a,inc _ (.inl ha)⟩ ha))
  exact U.finish R hh

theorem Outside.eight (R:S.Outside z i):
    ∃(B:Fin 8→Bool),∃N T X,S.Eight z i B N T X:=by
  let B:=fun a:Bool×I=>a.1
  let N:=fun a:Bool×I=>if a.1 then -S.row a.2 else S.row a.2
  let T:=fun a:Bool×I=>if a.1 then S.height a.2-S.row a.2 z+1 else S.height a.2+1
  have E:∀x:L4,S.sl i x=0→ (∀a,B a=false→N a x<T a)→ Site V 1 x:=by
    intro x _ hx
    apply (S.sl_iff _).mpr
    intro j
    have hh:S.row j x<S.height j+1:=hx (false,j) rfl
    unfold sl;omega
  have A:S.Seal z i B N T:=by
    constructor
    · rintro ⟨_|_,j⟩ p ⟨_,hp⟩
      · change p∈hull V at hp
        change extend (S.row j) p<((S.height j+1:ℤ):ℝ)
        push_cast;linarith only [(S.exact_hull p).mp hp j]
      change embed z-p∈hull V at hp
      have he:=(S.exact_hull _).mp hp j
      rw [map_sub,extend_at] at he
      change extend (-S.row j) p<((S.height j-S.row j z+1:ℤ):ℝ)
      rw [map_neg,LinearMap.neg_apply];push_cast;linarith only [he]
    intro x hx;by_contra! h
    refine R.miss ⟨x,z-x,E x hx (fun a _=>h a),(S.sl_iff _).mpr ?_,by abel⟩
    intro j
    have hh:-(S.row j x)<S.height j-S.row j z+1:=h (true,j)
    unfold sl;rw [map_sub];omega
  exact A.formation R E

end Oda.Concrete.Smooth

