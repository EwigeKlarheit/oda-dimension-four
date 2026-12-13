import M239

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

omit [Fintype I] in
theorem RingChange.back (K:S.RingChange z i ξ n t F) (hr:m= -n) (hs:s= -(t+1)):
    S.RingChange z i ξ m s F:=by
  obtain ⟨⟨x,hx,ex⟩,y,hy,ey⟩:=K
  rw[asTone_at,Int.cast_lt] at ex;rw[asTone_at,Int.cast_le] at ey
  refine ⟨⟨y,hy,?_⟩,x,hx,?_⟩
  · rw[asTone_at,Int.cast_lt,hr,AddMonoidHom.neg_apply,hs];omega
  rw[asTone_at,Int.cast_le,hr,AddMonoidHom.neg_apply,hs];omega

omit [Fintype I] in
theorem March.rev (H:S.March z i ξ n t F x y) (hr:m= -n) (hs:s= -(t+1)):
    S.March z i ξ m s F y x:=by
  refine ⟨H.hi,H.lo,?_,?_⟩
  · rw[hr,hs,AddMonoidHom.neg_apply];have :=H.f;omega
  rw[hr,hs,AddMonoidHom.neg_apply];have :=H.e;omega

omit [Fintype I] in
theorem JoinStep.reversal (J:S.JoinStep z i ξ n m t s F x₀ x₁ y₀ y₁)
    (hr:m= -n) (hs:s= -(t+1)):S.JoinStep z i (!ξ) n m t s (-F) y₁ y₀ x₁ x₀:=by
  have h: n= -m:=by rw[hr,neg_neg]
  refine ⟨J.right.rev h (by omega),by rw[Bool.not_not,neg_neg];exact J.left.rev hr hs,
    neg_lt_neg J.bd,neg_lt_neg J.ad,neg_lt_neg J.bc,neg_lt_neg J.ac,?_⟩
  rcases J.flat with ⟨e,f⟩|e
  · exact .inl ⟨congrArg Neg.neg f.symm,congrArg Neg.neg e.symm⟩
  exact .inr e.symm

theorem drift_reverse (hr:m= -n) (x y:L4) (F:Tone):
    drift m y x F= -drift n x y F:=by
  rw[drift_eq,drift_eq,hr,AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,Int.cast_neg,Int.cast_neg,
    show -↑(n x)- -↑(n y)=(n y:ℝ)-n x by ring,←neg_div,neg_sub]

theorem reach_reverse (hr:m= -n) (hs:s= -(t+1)) (h:n x<n y) (F:Tone) (l:ℝ):
    reachAt m s y x F l=reachAt n t x y F (1-l):=by
  have g:((n y:ℝ)-n x)≠0:=(sub_pos.mpr (Int.cast_lt.mpr h)).ne'
  rw[reachAt,reachAt,drift_reverse hr,drift_eq,hr,hs,AddMonoidHom.neg_apply]
  push_cast;field_simp;ring

end Oda.Concrete.Smooth

