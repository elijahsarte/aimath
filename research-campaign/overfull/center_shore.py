"""OpenAI Codex. Exact tests of the shore lower bounds."""


def replay(limit):
    profiles = 0
    exceptions = []
    for k in range(17, limit+1):
        for j in range(2, (k-5)//6+1):
            for s in range(2, k-2):
                assert s*(k-1-s) > k+2*j-1
            for s in (k-2, k-1):
                if s*(k+1-s) <= k+4*j+7:
                    assert (k, j, s) == (17, 2, 16)
                    exceptions.append((k, j, s))
            profiles += 1
    assert exceptions == [(17, 2, 16)]
    print(profiles, exceptions)


if __name__ == "__main__":
    replay(500)
