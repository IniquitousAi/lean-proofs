"""Empirical 2-SAT (Tarjan P) vs 3-SAT (DPLL critical phase transition) reproduction (Step 3)."""
import json
import pathlib
import random
import time

OUT = pathlib.Path(__file__).resolve().with_name("output.json")


def dpll(clauses, n_vars):
    nodes = 0

    def solve(cl, assign):
        nonlocal nodes
        nodes += 1
        # Unit propagation
        changed = True
        cl_cur = list(cl)
        assign = dict(assign)
        while changed:
            changed = False
            new_cl = []
            for c in cl_cur:
                unassigned = []
                sat = False
                for lit in c:
                    v = abs(lit)
                    val = assign.get(v)
                    if val is None:
                        unassigned.append(lit)
                    elif (lit > 0 and val) or (lit < 0 and not val):
                        sat = True
                        break
                if sat:
                    continue
                if not unassigned:
                    return False
                if len(unassigned) == 1:
                    u = unassigned[0]
                    assign[abs(u)] = u > 0
                    changed = True
                else:
                    new_cl.append(unassigned)
            cl_cur = new_cl
            if changed:
                break
        if not cl_cur:
            return True
        # Pick first unassigned variable from smallest clause
        best_c = min(cl_cur, key=len)
        var = abs(best_c[0])
        for val in (True, False):
            nxt = dict(assign)
            nxt[var] = val
            if solve(cl_cur, nxt):
                return True
        return False

    sat = solve(clauses, {})
    return sat, nodes


def two_sat_tarjan(clauses_2, n_vars):
    # Implication graph: node 0..2*n_vars-1; lit l>0 -> 2*(l-1), l<0 -> 2*(-l-1)+1
    def idx(lit):
        v = abs(lit) - 1
        return 2 * v if lit > 0 else 2 * v + 1

    N = 2 * n_vars
    adj = [[] for _ in range(N)]
    for a, b in clauses_2:
        adj[idx(-a)].append(idx(b))
        adj[idx(-b)].append(idx(a))

    index_cnt = 0
    indices = [-1] * N
    low = [0] * N
    on_stack = [False] * N
    st = []
    comp = [-1] * N
    scc_id = 0

    for root in range(N):
        if indices[root] != -1:
            continue
        call = [(root, 0)]
        indices[root] = low[root] = index_cnt
        index_cnt += 1
        st.append(root)
        on_stack[root] = True
        while call:
            u, pos = call[-1]
            if pos < len(adj[u]):
                call[-1] = (u, pos + 1)
                w = adj[u][pos]
                if indices[w] == -1:
                    indices[w] = low[w] = index_cnt
                    index_cnt += 1
                    st.append(w)
                    on_stack[w] = True
                    call.append((w, 0))
                elif on_stack[w]:
                    low[u] = min(low[u], indices[w])
            else:
                call.pop()
                if call:
                    parent = call[-1][0]
                    low[parent] = min(low[parent], low[u])
                if low[u] == indices[u]:
                    while True:
                        w = st.pop()
                        on_stack[w] = False
                        comp[w] = scc_id
                        if w == u:
                            break
                    scc_id += 1

    for v in range(n_vars):
        if comp[2 * v] == comp[2 * v + 1]:
            return False
    return True


def main():
    t0 = time.perf_counter()
    rng = random.Random(1971)

    two_sat_rows = []
    for n in (20, 40, 60):
        t2 = time.perf_counter()
        m = int(4.26 * n)
        for _ in range(10):
            cl2 = []
            for _ in range(m):
                vs = rng.sample(range(1, n + 1), 2)
                cl2.append([v if rng.random() < 0.5 else -v for v in vs])
            two_sat_tarjan(cl2, n)
        two_sat_rows.append({"n": n, "runs": 10, "ms": round((time.perf_counter() - t2) * 1000, 3)})

    three_sat_rows = []
    for n in (12, 16, 20):
        m = round(4.26 * n)
        nodes_list = []
        t3 = time.perf_counter()
        for _ in range(15):
            cl3 = []
            for _ in range(m):
                vs = rng.sample(range(1, n + 1), 3)
                cl3.append([v if rng.random() < 0.5 else -v for v in vs])
            _, nodes = dpll(cl3, n)
            nodes_list.append(nodes)
        three_sat_rows.append({
            "n": n,
            "m": m,
            "runs": 15,
            "mean_dpll_nodes": round(sum(nodes_list) / len(nodes_list), 1),
            "ms": round((time.perf_counter() - t3) * 1000, 3),
        })

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    res = {
        "card": "P = NP",
        "two_sat_tarjan_P": two_sat_rows,
        "three_sat_dpll_critical": three_sat_rows,
        "new_idea_probe": {
            "idea": "Contrast linear Tarjan SCC 2-SAT (in P) vs critical-ratio m/n=4.26 3-SAT DPLL branching blowup",
            "failure_source": "2-SAT reduces cleanly to O(n+m) SCC reachability, whereas 3-SAT clause splitting crosses into NP-complete phase-transition branching where all three classical barriers (relativization, natural proofs, algebrization) block P != NP.",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
