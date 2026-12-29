import JSP000496.Main

/-!
# Verification & Axiom Audit Entrypoint (`JSP-000496` / Erdős Problem #611)

Run:
```sh
lake build
lake env lean Check.lean
lake env leanchecker JSP000496
```
-/

#print axioms Erdos611.erdos_611_parts_i_disproved
#print axioms Erdos611.erdos_611_parts_i_strict_disproved
#print axioms Erdos611.erdos_611_parts_ii_complete
#print axioms Erdos611.erdos_611.parts.ii
#print axioms Erdos611.erdos_611_complete_resolution
#print axioms Erdos611.erdos_611_complete_resolution_strict
#print axioms Erdos611.erdos_611.variants.bollobas_erdos
#print axioms Erdos611.erdos_611.variants.bollobas_erdos_sharp
