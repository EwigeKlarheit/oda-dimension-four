import H23

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable (P : Pad) (B : I → Row)

structure Tip where
  i : I
  j : I
  x : L4
  d : L4
  e : L4
  hx : P.holds B x
  hx₁ : P.holds B (x+d)
  hx₂ : P.holds B (x+e)
  tight : (B i).s x = 0
  join : (B j).s x = 0
  hd : embed d ∈ P.axis
  he : embed e ∈ P.axis
  di : (B i).n d = 1
  dj : (B j).n d = 0
  ei : (B i).n e = 0
  ej : (B j).n e = 1

theorem top_tip [Fintype I] (hr : P.room) (hb : P.bounded B)
    (hg : P.regular B) (hin : ∃ y, P.site y ∧ ∀ j, 0 < (B j).s y)
    (f : R4 →ₗ[ℝ] ℝ) :
    ∃ M : P.Tip B, (∀ p, P.body B p → f p ≤ f (embed M.x)) ∧
      P.site (M.x+M.d+M.e) ∧ ∀ j, 0 < (B j).s (M.x+M.d+M.e) := by
  obtain ⟨y,hy,hy'⟩ := hin
  have hp : P.broad B := ⟨embed y,hy,fun j => by rw [Row.at_int];exact_mod_cast hy' j⟩
  obtain ⟨T,hT,ht,hb',hw⟩ := P.rim B hr hb hg hp
  let C : T → Row := fun i => B i
  have full (v) (h : P.holds C v) : P.holds B v := by
    have hp := P.real_of_int C h
    exact P.int_of_real B (ht _ hp.1 (fun k hk => hp.2 ⟨k,hk⟩))
  obtain ⟨i,e,M,hm⟩ := P.peak C hb' hw f
  exact ⟨⟨i,M.k,M.x,M.d,e,full _ M.hx,full _ (M.other hw),full _ M.hx',
    M.tight,M.join,M.hd,M.inside,M.de,M.dk,M.ee,M.ek⟩,
    fun p h => hm p ⟨h.1,fun k => h.2 k⟩,
    M.inside_corner hw B full ⟨y,hy,fun k => hy' k,hy'⟩⟩

namespace Tip
variable {P B} (M : P.Tip B)

def asMount : P.Mount B M.i M.e :=
  ⟨M.j,M.x,M.d,M.hx,M.hx₂,M.tight,M.join,M.hd,M.ei,M.di,M.ej,M.dj⟩

theorem coords {v : R4} (hv : v ∈ P.axis) :
    v = extend (B M.i).n v • embed M.d + extend (B M.j).n v • embed M.e :=
  M.asMount.coords hv

theorem eval (f : R4 →ₗ[ℝ] ℝ) {v : R4} (hv : v ∈ P.axis) :
    f v = extend (B M.i).n v * f (embed M.d) + extend (B M.j).n v * f (embed M.e) := by
  conv => lhs;rw [M.coords hv]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

end Tip
end Pad

end Oda.Concrete.Planar

