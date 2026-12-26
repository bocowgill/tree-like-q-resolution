module

public import Solution
public import TreeQRes.DAGCheck

open TreeQRes

namespace SharingFixtures

abbrev Wire := Var (Fin 2) (Fin 1)
abbrev Line := CertificateLine (Fin 2) (Fin 1)

def matrixOf (trace : Array Line) : Matrix (Fin 2) (Fin 1) :=
  (trace.toList.filterMap fun line => match line.rule with
    | .ax => some line.literals.toFinset
    | _ => none).toFinset

/-- Both resolution branches use the same reduction, with no other
reduction between them and the root. The first cut has one element. -/
def diamond : Array Line := #[
  ⟨[(.early 0,1),(.z,1)], .ax⟩,
  ⟨[(.early 0,1)], .ur 0 1⟩,
  ⟨[(.early 0,0),(.early 1,1)], .ax⟩,
  ⟨[(.early 0,0),(.early 1,0)], .ax⟩,
  ⟨[(.early 1,1)], .res 1 2 (.early 0)⟩,
  ⟨[(.early 1,0)], .res 1 3 (.early 0)⟩,
  ⟨[], .res 4 5 (.early 1)⟩
]

example : checkCertificate (matrixOf diamond) diamond = true := by decide
example : (certificateDAG diamond).reductionSequences ⟨6,by decide⟩ = {[⟨1,by decide⟩]} := by
  decide +kernel

/-- Both branch reductions depend on line 1. The two histories ending at
line 1 have distinct first reductions, so both survive deduplication. -/
def fork : Array Line := #[
  ⟨[(.early 0,1),(.z,1)], .ax⟩,
  ⟨[(.early 0,1)], .ur 0 1⟩,
  ⟨[(.early 0,0),(.early 1,1),(.z,1)], .ax⟩,
  ⟨[(.early 1,1),(.z,1)], .res 1 2 (.early 0)⟩,
  ⟨[(.early 1,1)], .ur 3 1⟩,
  ⟨[(.early 0,0),(.early 1,0),(.z,0)], .ax⟩,
  ⟨[(.early 1,0),(.z,0)], .res 1 5 (.early 0)⟩,
  ⟨[(.early 1,0)], .ur 6 0⟩,
  ⟨[], .res 4 7 (.early 1)⟩
]

example : checkCertificate (matrixOf fork) fork = true := by decide
example : (certificateDAG fork).reductions = 3 := by decide
example : (certificateDAG fork).reductionSequences ⟨8,by decide⟩ =
    {[⟨4,by decide⟩], [⟨4,by decide⟩,⟨1,by decide⟩],
     [⟨7,by decide⟩], [⟨7,by decide⟩,⟨1,by decide⟩]} := by
  decide +kernel

def forwardRef := diamond.set! 4 ⟨[(.early 1,1)], .res 4 2 (.early 0)⟩
def universalPivot := diamond.set! 4 ⟨[(.early 1,1)], .res 1 2 .z⟩

def keepsLate : Array Line := #[
  ⟨[(.z,1),(.late 0,1)], .ax⟩,
  ⟨[(.late 0,1)], .ur 0 1⟩
]

example : checkCertificate (matrixOf diamond) forwardRef = false := by decide
example : checkCertificate (matrixOf diamond) universalPivot = false := by decide
example : checkCertificate (matrixOf keepsLate) keepsLate = false := by decide

example : TreeQRes.SixBit.matrix.card = 22 := by decide +kernel

#eval IO.println "PASS DAG deduplication, distinct histories, and invalid-rule controls."

end SharingFixtures
