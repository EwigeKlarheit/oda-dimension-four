import M271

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
theorem RingChange.crossing (A:Rise (S.RingSites z i ξ) (asTone n) (t:ℝ))
    (E:Rise (S.RingSites z i (!ξ)) (asTone n) (t:ℝ))
    (h₀:A.slope F+E.slope (-F)<0) (h₁:0<A.slope G+E.slope (-G)):
    ∃j∈Set.Icc (0:ℝ) 1,∃l:ℝ, S.RingChange z i ξ n t (tip (braid F G j) (asTone n) l)∧
      S.RingChange z i (!ξ) n t (-(tip (braid F G j) (asTone n) l)):=by
  have hc:Continuous (fun v:ℝ=>A.slope (braid F G v)+E.slope (-braid F G v)):=
    (A.continuous (braid_continuous F G)).add (E.continuous (f:=fun v=> -braid F G v)
      (fun x=>by simp only [AddMonoidHom.neg_apply];exact (braid_continuous F G x).neg))
  obtain ⟨j,hj,he⟩:=intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0:ℝ)∈Set.Icc (A.slope (braid F G 0)+E.slope (-braid F G 0))
        (A.slope (braid F G 1)+E.slope (-braid F G 1)) by
      rw[braid_zero,braid_one];exact ⟨h₀.le,h₁.le⟩)
  refine ⟨j,hj,_,A.cross _,?_⟩
  have e:-(tip (braid F G j) (asTone n) (A.slope (braid F G j)))=
      tip (-braid F G j) (asTone n) (E.slope (-braid F G j)):=by
    apply AddMonoidHom.ext;intro x;rw[AddMonoidHom.neg_apply,tip_at,tip_at,AddMonoidHom.neg_apply]
    linarith only [congrArg (· * asTone n x) he]
  rw[e];exact E.cross _

omit [Fintype I] in
theorem RingChange.enlarge (K:S.RingChange z i ξ n t F) (h:0<r) (e:∀x,G x=r*F x):
    S.RingChange z i ξ n t G:=by
  have a (x:L4) (hx:Summit (S.RingSites z i ξ) F x):Summit (S.RingSites z i ξ) G x:=
    ⟨hx.1,fun y hy=>by rw[e,e];exact mul_le_mul_of_nonneg_left (hx.2 y hy) h.le⟩
  obtain ⟨⟨x,hx,ex⟩,y,hy,ey⟩:=K
  exact ⟨⟨x,a x hx,ex⟩,y,a y hy,ey⟩

end Oda.Concrete.Smooth

