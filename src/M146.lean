import M145

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

theorem bit_excess (d a:ℤ)
    (h:bitInt (!highBit d)*a≤bitInt (highBit d)*a):
    bitInt (highBit d)*a≤d*a:=by
  by_cases e:0<d
  · rw[(highBit_pos _).mpr e] at h ⊢
    norm_num [bitInt] at h ⊢
    nlinarith
  rw[(highBit_neg _).mpr (by omega)] at h ⊢
  norm_num [bitInt] at h ⊢
  exact mul_nonneg_of_nonpos_of_nonpos (by omega) h

def atCube (u w n:L4→+ℤ) (o x:L4) : CubePt :=
  (highBit (u x-u o),highBit (w x-w o),highBit (n x-n o))

variable {B : CubePt→Bool} {X:CubePt→L4} {N:CubePt→L4→+ℤ} {T:CubePt→ℤ}

namespace Brick
variable {o e f g:L4} {u w:L4→+ℤ} (L:Brick S i X o e f g u w n)
include L

omit [Fintype I] in
theorem dot_at (q:CubePt) (p:L4→+ℤ) : p (X q) =
    p o+bitInt q.1*p e+bitInt q.2.1*p f+bitInt q.2.2*p g:=by
  rw[L.coord]
  simp only [map_add,map_zsmul]
  simp only [zsmul_eq_mul,Int.cast_id]

omit [Fintype I] in
theorem dot_bound (p:L4→+ℤ) (hx:S.row i (x-o)=0)
    (h:∀q,p (X q)≤p (X (atCube u w n o x))):
    p (X (atCube u w n o x))≤p x:=by
  have e1:=congrArg p (L.basis.expand (x-o) hx)
  simp only [map_add,map_zsmul,map_sub] at e1
  simp only [zsmul_eq_mul,Int.cast_id] at e1
  simp only [L.dot_at,atCube] at h ⊢
  let a:=highBit (u x-u o)
  let b:=highBit (w x-w o)
  let c:=highBit (n x-n o)
  have H1:=bit_excess (u x-u o) (p e) (by
    have e2:=h (!a,b,c);dsimp [a,b,c] at e2;omega)
  have H2:=bit_excess (w x-w o) (p f) (by
    have e2:=h (a,!b,c);dsimp [a,b,c] at e2;omega)
  have H3:=bit_excess (n x-n o) (p g) (by
    have e2:=h (a,b,!c);dsimp [a,b,c] at e2;omega)
  omega

omit [Fintype I] in
theorem forbidden (A:S.Team z i B N T X)
    (hx:S.Zone z i c (embed x)) : B (atCube u w n o x)≠c:=by
  intro ec
  let q:=atCube u w n o x
  have e0:= (A.hit (false,false,false)).fit.1
  rw[L.coord] at e0
  simp only [bitInt,Bool.false_eq_true,if_false,zero_smul,add_zero] at e0
  have hr:S.row i (x-o)=0:=by
    have h:=hx.level;unfold sl at h e0;rw[map_sub];omega
  have b:=L.dot_bound (N q) hr (fun a=>by
    rw[show atCube u w n o x=q from rfl,(A.hit q).eq]
    exact (A.hit a).le q)
  have hb: N q x<T q:=(A.valid q).site (by rwa[show B q=c from ec])
  exact (not_lt.mpr b) (by rwa[show atCube u w n o x=q from rfl,(A.hit q).eq])

end Brick

end Oda.Concrete.Smooth

