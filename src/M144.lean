import M143

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {B : CubePt→Bool} {X:CubePt→L4} {N:CubePt→L4→+ℤ} {T:CubePt→ℤ}

theorem axis_double (f:CubePt→Bool) (e:∀q:CubePt,n (X q)-t=bitInt (f q))
    (bot:∃q,f q=false) (top:∃q,f q=true):Double X n t:=by
  constructor
  · intro q;have h:=e q;unfold bitInt at h;split at h <;> omega
  · obtain ⟨q,hq⟩:=bot;have h:=e q;rw[hq] at h;change _=0 at h;exact ⟨q,by omega⟩
  obtain ⟨q,hq⟩:=top;have h:=e q;rw[hq] at h;change _=1 at h;exact ⟨q,by omega⟩

theorem count_layer (H:Balanced B X) (f:CubePt→Bool)
    (e:∀q:CubePt,n (X q)-t=bitInt (f q)) (D:Double X n t)
    (a b c d:CubePt) (l:Bool)
    (ne:a≠b∧a≠c∧a≠d∧b≠c∧b≠d∧c≠d)
    (cover:∀x,f x=l↔x=a∨x=b∨x=c∨x=d):
    countFour (B a) (B b) (B c) (B d)=2:=by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩:=ne
  cases l
  · apply H n t D a b c d
    refine ⟨ab,ac,ad,bc,bd,cd,?_⟩
    intro x;rw[←cover];have h:=e x
    cases eq:f x <;> rw[eq] at h <;> norm_num [bitInt] at h ⊢ <;> omega
  apply H _ _ D.flip a b c d
  refine ⟨ab,ac,ad,bc,bd,cd,?_⟩
  intro x;rw[←cover,AddMonoidHom.neg_apply];have h:=e x
  cases eq:f x <;> rw[eq] at h <;> norm_num [bitInt] at h ⊢ <;> omega

structure Brick (S:Smooth V I) (i:I) (X:CubePt→L4) (o e f g:L4) (u w n:L4→+ℤ) : Prop where
  basis: S.Triad i n e f g u w
  coord:∀q:CubePt,X q=o+bitInt q.1 • e+bitInt q.2.1 • f+bitInt q.2.2 • g

namespace Brick
variable {o e f g:L4} {u w:L4→+ℤ} (L:Brick S i X o e f g u w n)
include L
omit [Fintype I] in
theorem first (q:CubePt):u (X q)-u o=bitInt q.1:=by
  rw[L.coord];simp only [map_add,map_zsmul];simp only [zsmul_eq_mul,Int.cast_id,L.basis.ue,L.basis.uf,L.basis.ug];ring
omit [Fintype I] in
theorem middle (q:CubePt):w (X q)-w o=bitInt q.2.1:=by
  rw[L.coord];simp only [map_add,map_zsmul];simp only [zsmul_eq_mul,Int.cast_id,L.basis.we,L.basis.wf,L.basis.wg];ring
omit [Fintype I] in
theorem last (q:CubePt):n (X q)-n o=bitInt q.2.2:=by
  rw[L.coord];simp only [map_add,map_zsmul];simp only [zsmul_eq_mul,Int.cast_id,L.basis.ne,L.basis.nf,L.basis.ng];ring
omit [Fintype I] in
theorem width1:Double X u (u o):=axis_double (·.1) L.first ⟨(false,false,false),rfl⟩
  ⟨(true,true,true),rfl⟩
omit [Fintype I] in
theorem width2:Double X w (w o):=axis_double (·.2.1) L.middle ⟨(false,false,false),rfl⟩
  ⟨(true,true,true),rfl⟩
omit [Fintype I] in
theorem width3:Double X n (n o):=axis_double (·.2.2) L.last ⟨(false,false,false),rfl⟩
  ⟨(true,true,true),rfl⟩
end Brick

end Oda.Concrete.Smooth

