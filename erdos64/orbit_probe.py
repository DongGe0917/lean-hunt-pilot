import sys, time
import satenc
t0 = time.time()
try:
    adj, info = satenc.solve_cegar(20, [4, 8, 16], regular=3, orbit=16,
                                   max_rounds=20000, verbose=True)
    print("VERDICT:", "COUNTEREXAMPLE" if adj else "UNSAT", info,
          f"wall {time.time()-t0:.1f}s", flush=True)
except RuntimeError as e:
    print("NO VERDICT:", e, f"wall {time.time()-t0:.1f}s", flush=True)
