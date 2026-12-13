import M147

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

namespace Brick
variable {o e f g:L4} {u w:L4→+ℤ} (L:Brick S i X o e f g u w n)
include L
omit [Fintype I] in
theorem reflected (q:CubePt):X q+X (CubePt.rev q)=o+o+e+f+g:=by
  rw[L.coord,L.coord]
  dsimp [CubePt.rev]
  have he : bitInt q.1 • e+bitInt (!q.1) • e=e:=by rw[←add_smul,bit_add_rev,one_smul]
  have hf : bitInt q.2.1 • f+bitInt (!q.2.1) • f=f:=by rw[←add_smul,bit_add_rev,one_smul]
  have hg : bitInt q.2.2 • g+bitInt (!q.2.2) • g=g:=by rw[←add_smul,bit_add_rev,one_smul]
  calc
    _=o+o+(bitInt q.1 • e+bitInt (!q.1) • e)+
       (bitInt q.2.1 • f+bitInt (!q.2.1) • f)+(bitInt q.2.2 • g+bitInt (!q.2.2) • g):=by abel
    _=_:=by rw[he,hf,hg]

omit [Fintype I] in
theorem flip_point (h:x+y=o+o+e+f+g):
    atCube u w n o y=CubePt.rev (atCube u w n o x):=by
  have H(p:L4→+ℤ)(hp:p e+p f+p g=1): highBit (p y-p o)= !highBit (p x-p o):=by
    have hh:=congrArg p h;simp only [map_add] at hh
    rw[show p y-p o=1-(p x-p o) by omega,highBit_reverse]
  exact Prod.ext (H u (by rw[L.basis.ue,L.basis.uf,L.basis.ug];decide))
    (Prod.ext (H w (by rw[L.basis.we,L.basis.wf,L.basis.wg];decide))
      (H n (by rw[L.basis.ne,L.basis.nf,L.basis.ng];decide)))

theorem exclude (A:S.Eight z i B N T X) (R:S.Outside z i) (H:Balanced B X):False:=by
  rcases L.colors H with h|h|h|h
  · obtain ⟨x,y,hx,hy,e⟩:=A.center R CubePt.rev h L.reflected
    have u₀:=L.forbidden A.toTeam hx
    have u₁:=L.forbidden A.toTeam hy
    rw[L.flip_point e,h] at u₁
    cases hn:B (atCube u w n o x) <;> simp [hn] at u₀ u₁
  · apply A.toTeam.not_xor R L.width1 w (w o) (B (false,false,false))
    intro c x hx
    have hf:=L.forbidden A.toTeam hx;rw[h] at hf;exact hf
  · apply A.toTeam.not_xor R L.width1 n (n o) (B (false,false,false))
    intro c x hx
    have hf:=L.forbidden A.toTeam hx;rw[h] at hf;exact hf
  apply A.toTeam.not_xor R L.width2 n (n o) (B (false,false,false))
  intro c x hx
  have hf:=L.forbidden A.toTeam hx;rw[h] at hf;exact hf
end Brick

end Oda.Concrete.Smooth

