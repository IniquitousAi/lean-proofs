"""Empirical finite-time blow-up vs diffusive smoothing probe for Navier-Stokes (Step 3)."""
import json
import pathlib
import time

OUT = pathlib.Path(__file__).resolve().with_name("output.json")


def blowup_ode(u0=1.0, dt=1e-5, t_max=2.0, cap=1e12):
    """Explicit Euler on u' = u^2; exact solution u0/(1-u0 t) diverges at t=1/u0."""
    u = u0
    t = 0.0
    while t < t_max and u < cap:
        u = u + dt * (u * u)
        t += dt
    return t, u


def linear_decay(u0=1.0, dt=1e-3, steps=5000):
    """u' = -u stays bounded and decays; the linear model never blows up."""
    u = u0
    for _ in range(steps):
        u = u + dt * (-u)
    return u


def heat_1d(n=64, dt=1e-4, steps=4000):
    """Explicit 1D heat equation u_t = u_xx with a hot spot: diffusion keeps max bounded."""
    u = [0.0] * n
    u[n // 2] = 100.0
    dx = 1.0 / (n - 1)
    alpha = dt / (dx * dx)
    assert alpha <= 0.5, alpha
    maxes = []
    for _ in range(steps):
        nu = u[:]
        for i in range(1, n - 1):
            nu[i] = u[i] + alpha * (u[i + 1] - 2 * u[i] + u[i - 1])
        u = nu
        maxes.append(max(u))
    return maxes[0], maxes[-1], min(maxes)


def discrete_recurrence(u0=1, steps=10):
    u = u0
    outs = [u]
    for _ in range(steps):
        u = u + u * u
        outs.append(u)
    return outs


def main():
    t0 = time.perf_counter()

    t_blow, u_end = blowup_ode()
    decay_end = linear_decay()
    heat_first, heat_last, heat_min = heat_1d()
    disc = discrete_recurrence()

    elapsed_ms = round((time.perf_counter() - t0) * 1000, 3)
    res = {
        "card": "Navier-Stokes",
        "quadratic_blowup": {
            "ode": "u' = u^2, u(0)=1",
            "exact_blowup_time": 1.0,
            "euler_detected_blowup_time": round(t_blow, 6),
            "u_at_detection": u_end,
        },
        "linear_control": {"ode": "u' = -u", "u_after": round(decay_end, 6), "bounded": decay_end < 1.0},
        "heat_diffusion": {
            "scheme": "explicit 1D u_t = u_xx, 64 cells, alpha=0.4",
            "max_first": round(heat_first, 4),
            "max_last": round(heat_last, 4),
            "max_never_rose_above_initial": heat_min <= heat_first + 1e-12,
        },
        "discrete_recurrence": {"u_n+1 = u_n + u_n^2, u0=1": disc, "doubles_at_least": all(disc[i + 1] >= 2 * disc[i] for i in range(len(disc) - 1))},
        "new_idea_probe": {
            "idea": "Compare the quadratic nonlinearity (finite-time blow-up) with the diffusive term (bounded smoothing) in a one-dimensional toy of the Navier-Stokes tension.",
            "failure_source": "The 3D Navier-Stokes existence/blow-up question has no accepted proof; public Lean-checked claims cover only the forced version with an outside push and have no outside review.",
        },
        "elapsed_ms": elapsed_ms,
    }
    OUT.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
