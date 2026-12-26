# Arm polynomials, interpolation and cyclicity

Supplement to the preprint by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

For legal arrays and positive q the six restricted arm polynomials give the specified monic gcds and squarefree coprime remainders. The operator identities and uniqueness of the two interpolation polynomials are on the interior concentration subspaces. Endpoint cyclicity supplies a finite transfer test for maps with the stated invariance, intertwining and moment properties.

## Scope

The analytic elliptic transform and the contour and convergence arguments are separate. The finite transfer test assumes its map and scalar identities.

The local archive contains the 86 unchanged Lean dependencies from the manuscript package. Extract it in this directory before building.

## Reproduction

Use Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run the following commands from this directory with the pinned Mathlib build and its dependencies on `LEAN_PATH`. Each command must succeed. The added modules contain 19 axiom queries. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
export LEAN_PATH=".:$LEAN_PATH"
unzip -n Dependencies.zip
for m in Flux QBase QShift QFlux Pearson Wigner Compress Geo FiniteCounts Torus Angular Radial Det Gauss Coefficients Characters Exchange Lift Monomials Symmetry Identity QGrid JBDefs QPoly Contig Orth Normalize Racah Endpoints FullOrth Complement Orient Reverse Ratio Transfer Spectral JDefs JInv JP JPBand JBBase JPTransport JointBandNonzero JointDoublet JointArmCyclic JointArmSimple JointCrossBand JFrames JBasis JCharts JCompare JGrid JNAction JNBalance JNFlag JN JBIdent JBOff JBRev JBStep JBAction JCorner Standard JSym JNCyclic JTrial Degree ExactDegree Factor Eigen Support Corners Convention Derivative Bridge Ordinary Upper InteriorCount Final JCount JPSimple JGraph JointDoubletDimension JointDoubletTriality JointCharpolyMultiplicity JointCharpolyTriality ArmFactors ArmRestrictions OperatorCalibration EndpointCyclicity
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v ArmRestrictions
leanchecker --fresh -v OperatorCalibration
leanchecker --fresh -v EndpointCyclicity
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
