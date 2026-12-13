import M16

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

namespace Team
variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R
theorem weak_no_tie (H:S.Legal z i (B a) n (n (X a)))
    (hw:∀q,n (X q)≤n (X a)) (he:n (X b)=n (X a)) : b=a:=by
  classical
  have E:=A.toSeal.replace H (fun _=>A.transit R H)
  obtain ⟨W,Y,hw',U⟩:=E.complete (E.need R (A.card R).le)
  have F:=((A.hit a).fit.replace n).keep hw' U.bars
  obtain ⟨q,hq⟩:=U.weak (A.card R) (A.hit b).fit.1 (by
    intro l
    apply le_trans _ (hw' l)
    by_cases hh:l=a
    · subst l;simpa using hw b
    simpa [hh] using (A.hit b).le l)
  have eq:q=a:=by
    by_contra hh
    have h:=(U.hit q).fit.2 a (Ne.symm hh)
    rw [←hq,←F.eq] at h
    simp only [Function.update_self] at h
    exact he.not_lt h
  subst q
  exact A.distinct (hq.trans (U.only (A.card R) F).symm)

theorem expose (H:S.Legal z i (B a) n (n (X a))) (hne:b≠a) : n (X b)<n (X a):=by
  by_contra! h
  let C:={q:α|q≠a}
  obtain ⟨k,m,hk,hm,hw,q,hq,he⟩:=weight_cross (Set.toFinite C)
    (fun q=>N a (X a)-N a (X q)) (fun q=>n (X a)-n (X q))
    (fun q hq=>sub_pos.mpr (A.below hq)) ⟨b,hne,sub_nonpos.mpr h⟩
  let r:=k • N a+m • n
  have hr:S.Legal z i (B a) r (r (X a)):=(A.clean a).pivot H hk hm
  have eq(q):r (X a)-r (X q)=k*(N a (X a)-N a (X q))+m*(n (X a)-n (X q)):=by
    simp [r];ring
  apply hq
  apply A.weak_no_tie R hr _ (sub_eq_zero.mp ((eq q).trans he)).symm
  intro l
  by_cases h:l=a
  · exact (congrArg (r ∘ X) h).le
  rw [←sub_nonneg,eq];exact hw _ h

end Team

end Oda.Concrete.Smooth

