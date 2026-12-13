import M190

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

variable {c d:ℤ}

variable {ξ:Bool}
variable {F G:Tone} {x₀ x₁ y₀ y₁:L4} {r s' k' ρ:ℝ}

def Lip (S:Smooth V I) (z:L4) (i:I) (ξ:Bool) (F:Tone) (x:L4):Prop:=
  S.Zone z i ξ (embed x) ∧ ∀y,S.sl i y=0→(∃v,Summit (S.RingSites z i ξ) F v∧F y<F v)→F y≤F x

omit [Fintype I] in
theorem NearLip.bot (h:S.NearLip i 0 F x):S.Lip z i false F x:=by
  have e:S.RingSites z i false=S.deck i 0:=by ext v;exact Zone.bot_equiv
  exact ⟨Zone.bot_equiv.mpr h.1,by rw [e];exact h.2⟩

omit [Fintype I] in
theorem NearLip.top (h:S.NearLip i 1 F x) (hd:S.D z i=1):S.Lip z i true (-F) (z-x):=by
  refine ⟨(Tests39.flip hd x).mp h.1,?_⟩
  rintro y hy ⟨v,hv,lt⟩
  have e: Summit (S.deck i 1) F (z-v):=by
    have f:=(Tests39.summit_flip (F:=-F) hd (z-v)).mpr (by rw[sub_sub_cancel];exact hv)
    rwa[neg_neg] at f
  have l:=h.2 (z-y) (by rw[S.sl_sub,hd,hy,sub_zero])
    ⟨z-v,e,by rw[map_sub,map_sub];rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply] at lt;linarith⟩
  rw[map_sub] at l
  rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,map_sub];linarith

structure March (S:Smooth V I) (z:L4) (i:I) (ξ:Bool) (n:L4→+ℤ) (t:ℤ) (F:Tone)
    (x y:L4):Prop where
  lo:S.Lip z i ξ F x
  hi:S.Lip z i ξ F y
  e:n x≤t
  f:t<n y

structure JoinStep (S:Smooth V I) (z:L4) (i:I) (ξ:Bool) (n m:L4→+ℤ) (t s:ℤ)
    (F:Tone) (x₀ x₁ y₀ y₁:L4):Prop where
  left : S.March z i ξ n t F x₀ x₁
  right : S.March z i (!ξ) m s (-F) y₀ y₁
  ac : F y₀ < F x₀
  ad : F y₁ < F x₀
  bc : F y₀ < F x₁
  bd : F y₁ < F x₁
  flat : (F x₀=F x₁ ∧ F y₀=F y₁) ∨ x₁-x₀=y₀-y₁

omit [Fintype I] in
theorem JoinStep.flip (J:S.JoinStep z i ξ n m t s F x₀ x₁ y₀ y₁):
    S.JoinStep z i (!ξ) m n s t (-F) y₀ y₁ x₀ x₁:=by
  refine ⟨J.right,by rw[Bool.not_not,neg_neg];exact J.left,
    neg_lt_neg J.ac,neg_lt_neg J.bc,neg_lt_neg J.ad,neg_lt_neg J.bd,?_⟩
  rcases J.flat with ⟨h,k⟩|e
  · exact .inl ⟨congrArg Neg.neg k,congrArg Neg.neg h⟩
  exact .inr (by rw[←neg_sub,←e,neg_sub])

end Oda.Concrete.Smooth

