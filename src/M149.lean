import M148

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

namespace Pane
variable (P:Pane X n t)
def tag (a b:Bool):α:= if a then if b then P.d else P.b else if b then P.c else P.a

theorem at_tag (a b:Bool):
    X (P.tag a b)=X P.a+bitInt a • P.e+bitInt b • P.f:=by
  cases a <;> cases b <;> simp[tag,bitInt,P.d_eq,e,f]

def pair (Q:Pane X (-n) (-(t+1))) (q:CubePt):α:=
  if q.2.2 then Q.tag q.1 q.2.1 else P.tag q.1 q.2.1

omit [Fintype I] in
theorem bricks (Q:Pane X (-n) (-(t+1))) (he:Q.e=P.e) (hf:Q.f=P.f)
    {u w:L4→+ℤ} (D:S.Triad i n P.e P.f (X Q.a-X P.a) u w):
    S.Brick i (X ∘ P.pair Q) (X P.a) P.e P.f (X Q.a-X P.a) u w n:=by
  refine ⟨D,?_⟩
  rintro ⟨a,b,c⟩
  cases c
  · simp [pair,at_tag,bitInt]
  simp only [Function.comp_apply,pair,ite_true,Q.at_tag,he,hf,
    show bitInt true=1 from rfl,one_smul]
  abel
end Pane

omit [Fintype I] in
theorem Brick.arrow {o e f g:L4} {u w:L4→+ℤ} {K:CubePt→α}
    (L:S.Brick i (X ∘ K) o e f g u w n):Function.Injective K:=by
  intro a b h
  have hh : (X ∘ K) a=(X ∘ K) b:=congrArg X h
  apply Prod.ext
  · apply bit_inj;rw[←L.first,←L.first,hh]
  apply Prod.ext
  · apply bit_inj;rw[←L.middle,←L.middle,hh]
  apply bit_inj;rw[←L.last,←L.last,hh]

theorem Eight.no_translate [Fintype α] (A:S.Eight z i B N T X) (R:S.Outside z i)
    (H:Balanced B X) (P:Pane X n t) (Q:Pane X (-n) (-(t+1))) (he:Q.e=P.e) (hf:Q.f=P.f):
    False:=by
  have ht:=Q.block.one;rw[AddMonoidHom.neg_apply,neg_inj] at ht
  obtain ⟨u,w,D⟩:=A.toTeam.basis (A.toTeam.card R) P ht
  have L:=P.bricks Q he hf D
  let f : CubePt≃α:= Equiv.ofBijective (P.pair Q)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨L.arrow,by
      rw[A.toTeam.card R];decide⟩)
  exact L.exclude (A.reindex f) R (H.reindex f)

end Oda.Concrete.Smooth

