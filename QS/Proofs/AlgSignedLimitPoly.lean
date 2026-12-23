module

public import Mathlib.Algebra.Ring.Basic

/-! Homogeneous signed equations. The two row parts have coefficients
g = G/k² and a = p/r. The arguments w,y,z and r,l,o are respectively
the first three jets of the large and complementary coordinates, each
divided by its own zeroth jet and the corresponding power of the scale. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd


noncomputable section

variable {R : Type} [CommRing R]

def pq (a b w h j : R) :=
  (8*h-4*j)*a^2 + (8*j-6*h+4)*a*b - (4*j-2*h)*b^2 - 4*h*a*w

def sq (b w Z : R) := (6-4*Z)*b-2*w

def pc (a b w y z r l o : R) :=
  -8*a^2*b-16*a^2*r-16*a^2*w-10*a*b^2-10*a*b*r-24*a*b*w+12*a*l+
  20*a*r*w-4*a*w^2+4*a*y+5*b^2*r-5*b^2*w+5*b*l-5*b*y+2*l*w+2*o-2*r*y-2*z

def sc (a b w y d Z : R) :=
  (8*a*b-10*b^2-6*b*w)*Z+8*a^2-22*a*b+10*a*w+3*b^2*d-b*w-y

def pm (a b w y z r l o : R) :=
  -384*a^4+552*a^3*b+816*a^3*r+1296*a^3*w+224*a^2*b^2+124*a^2*b*r+
  688*a^2*b*w-504*a^2*l-648*a^2*r*w+120*a^2*w^2-120*a^2*y-90*a*b^3-
  86*a*b^2*r-68*a*b^2*w-44*a*b*l-106*a*b*r*w-126*a*b*w^2+28*a*b*y-
  84*a*l*w-168*a*r*w^2-72*a*r*y-180*a*w*y-45*b^3*r-45*b^3*w-45*b^2*l-
  72*b^2*r*w-45*b^2*y+18*b*l*w+18*b*r*y+24*l*y+12*o*w+12*r*z

def sm (a b w y d Z : R) :=
  (-72*a^2*b+16*a*b^2-60*a*b*w+90*b^3+66*b^2*w+12*b*y)*Z+
  (-90*a*b^2+13*b^3-3*b^2*w)*d-192*a^3+564*a^2*b-108*a^2*w-36*a*b^2+
  92*a*b*w-42*a*w^2+27*b^3-15*b^2*w-15*b*y

def Q (a b w h j g d Z : R) :=
  g*pq a b w h j + a*sq b w Z - d*b^2
def C (a b w y z r l o g d Z : R) :=
  g*pc a b w y z r l o + a*sc a b w y d Z
def M (a b w y z r l o g d Z : R) :=
  g*pm a b w y z r l o + a*sm a b w y d Z


end

end QS.ParticularAlg.ConicEnd
