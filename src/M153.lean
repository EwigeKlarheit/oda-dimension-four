import M152

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
variable {p q u w:L4→+ℤ} {r l k a b:ℤ}

def RingSites (S:Smooth V I) (z:L4) (i:I) (c:Bool) := {x:L4|S.Zone z i c (embed x)}

omit [Fintype I] in
theorem finite_ring (hi:S.D z i=1) (c:Bool):(S.RingSites z i c).Finite:=by
  cases c
  · exact (S.finite_deck i 0).subset fun _ hx=>Zone.bot_equiv.mp hx
  apply ((S.finite_deck i 1).image (fun x=>z-x)).subset
  intro x hx;exact ⟨z-x,(Zone.top_equiv hi).mp hx,sub_sub_cancel z x⟩

structure Spear (S:Smooth V I) (z:L4) (i:I) (c:Bool) (X:α→L4) (b:α)
    (p:L4→+ℤ):Prop where
  site: ∀x,S.Zone z i c (embed x)→p x<p (X b)
  rest: ∀a,a≠b → p (X a)<p (X b)

omit [Fintype I] in
theorem Team.spear (A:S.Team z i B N T X) {a:α} (e:B a=c) :
    S.Spear z i c X a (N a):=by
  subst c
  exact ⟨fun x hx=>by rw[(A.hit a).eq];exact (A.valid a).site hx,fun _ h=>A.below h⟩

omit [Fintype I] in
theorem Spear.boost [Fintype α] {a:α} (H:S.Spear z i c X a p)
    (hi:S.D z i=1) (q:L4→+ℤ):
    ∃k:ℤ,S.Spear z i c X a (k • p+q):=by
  have hf: (S.RingSites z i c ∪ Set.range X).Finite:=
    (finite_ring hi c).union (Set.finite_range X)
  obtain ⟨b,hb⟩:=(hf.image q).bddAbove
  let k:=max 0 (b-q (X a))+1
  have aux(x:L4)(hx:x∈S.RingSites z i c ∪ Set.range X)(ep:p x<p (X a)):
      (k • p+q) x<(k • p+q) (X a):=by
    have bound:q x≤b:=hb ⟨x,hx,rfl⟩
    rw[AddMonoidHom.add_apply,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,
      AddMonoidHom.smul_apply,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id]
    have hk:0≤k:=by unfold k;omega
    have hq:b-q (X a)<k:=by unfold k;omega
    nlinarith [mul_nonneg hk (show 0≤p (X a)-p x-1 by omega)]
  exact ⟨k,fun x hx=>aux x (.inl hx) (H.site _ hx),fun b hb=>aux _ (.inr ⟨b,rfl⟩) (H.rest b hb)⟩

end Oda.Concrete.Smooth

